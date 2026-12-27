#!/usr/bin/env python3
"""Join the Lean sources, the texts in reading/ and what Lean reports about dependencies into the reading page.

    lake env lean reader/Deps.lean > reader/deps.jsonl
    python3 reader/build.py [--out build/site] [--texts reading] [--strict]

The program stops when a text does not fit the sources: an unknown declaration, a step whose lines are not
found exactly once, a link to nothing. With --strict every public theorem has to occur in some text.
"""
import argparse, base64, collections, gzip, hashlib, html, json, re, shutil, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
KIND = {"theorem": ("T", "Theorem"), "lemma": ("L", "Lemma"), "definition": ("D", "Definition"), "example": ("E", "Example")}
wrong = []


def fault(*words):
    wrong.append(" ".join(map(str, words)))


def inline(text, ids, own):
    """$…$ to formula spans, `…` to code, [[id|words]] to links, the rest escaped."""
    out = []
    for part in re.split(r"(\$\$.+?\$\$|\$[^$]+\$|`[^`]+`|\[\[[^\]]+\]\])", text, flags=re.S):
        if part.startswith("$$"):
            out.append(f'<span class="dm">{html.escape(part[2:-2])}</span>')
        elif part.startswith("$") and len(part) > 1:
            out.append(f'<span class="m">{html.escape(part[1:-1])}</span>')
        elif part.startswith("`"):
            out.append(f"<code>{html.escape(part[1:-1])}</code>")
        elif part.startswith("[["):
            key, _, words = part[2:-2].partition("|")
            if key not in ids:
                fault(own, "links to the unknown result", key)
                continue
            out.append(f'<a class="r" href="#p={key}" data-n="{key}">{html.escape(words or ids[key]["title"])}</a>')
        else:
            plain = html.escape(part, quote=False)
            out.append(re.sub(r"\*([^*]+)\*", r"<em>\1</em>", re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", plain)))
    return "".join(out)


def paragraphs(texts, ids, own):
    return "".join(f"<p>{inline(t, ids, own)}</p>" for t in texts)


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--out", default=str(ROOT / "build/site"))
    a.add_argument("--texts", default=str(ROOT / "reading"))
    a.add_argument("--deps", default=str(HERE / "deps.jsonl"))
    a.add_argument("--strict", action="store_true")
    a = a.parse_args()
    site = json.loads((HERE / "site.json").read_text())
    declared = [json.loads(line) for line in open(a.deps)]
    ours = {d["name"]: d for d in declared if "statement" in d}
    byid = {d["id"]: d for d in declared}
    source = {m: (ROOT / (m.replace(".", "/") + ".lean")).read_text() for m in sorted({d["module"] for d in ours.values()})}
    lines = {m: s.split("\n") for m, s in source.items()}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for d in ours.values():
        if set(d["axioms"]) - allowed:
            fault(d["name"], "uses", sorted(set(d["axioms"]) - allowed))

    order = site["files"]
    units = []
    for path in sorted(Path(a.texts).glob("*.json"), key=lambda p: order.index(p.stem) if p.stem in order else 99):
        u = json.loads(path.read_text())
        if u.get("file") not in order:
            fault(path.name, "is not named in site.json")
        units.append(u)
    results = [dict(r, file=u["file"], field=u["field"]) for u in units for r in u["results"]]
    ids = {r["id"]: r for r in results}
    if len(ids) != len(results):
        fault("two results share an id:", [k for k, n in collections.Counter(r["id"] for r in results).items() if n > 1])

    # which declaration belongs to which result: the first text that lists it
    owner = {}
    for r in results:
        for l in r["lean"]:
            full = l["name"] if l["name"] in ours else "LangtonAnt." + l["name"]
            if full not in ours:
                fault(r["id"], "names the unknown declaration", l["name"])
                continue
            l["full"] = full
            owner.setdefault(ours[full]["id"], r["id"])

    def formal(r):
        """Other results on which the Lean declarations of r rest, through unnamed helpers as well."""
        seen, todo, out = set(), [ours[l["full"]]["id"] for l in r["lean"] if "full" in l], []
        while todo:
            i = todo.pop()
            if i in seen or i not in byid or "statement" not in byid[i]:
                continue
            seen.add(i)
            if owner.get(i, r["id"]) != r["id"]:
                if owner[i] not in out:
                    out.append(owner[i])
                continue
            todo += byid[i]["statement"] + byid[i]["proof"]
        return out

    root = {"id": "library", "kind": "theorem", "title": site["first"]["title"], "role": site["first"]["role"], "file": None, "field": "The library",
            "statement": site["first"]["statement"], "proof": site["first"]["proof"], "uses": {}, "lean": [], "heading": site["first"]["heading"]}
    for k in site["first"]["results"]:
        if k in ids:
            root["uses"][k] = site["first"]["results"][k]
        else:
            fault("site.json: the first page names the unknown result", k) if a.strict else None
    ids["library"] = root
    results.insert(0, root)
    place = {r["id"]: i for i, r in enumerate(results)}
    for r in results:
        for k in r.get("uses", {}):
            if k not in ids:
                fault(r["id"], "uses the unknown result", k)
        said = [place[k] for k in r.get("uses", {}) if k in ids]
        found = [place[k] for k in formal(r)] if r["lean"] else []
        r["u"], r["f"] = said, [k for k in found if k not in said and k != place[r["id"]]]

    layer, up, todo = {0: 0}, {}, [0]
    while todo:
        i = todo.pop(0)
        for j in results[i]["u"] + results[i]["f"]:
            if j not in layer:
                layer[j], up[j] = layer[i] + 1, i
                todo.append(j)
    for i, r in enumerate(results):
        if i not in layer:      # nothing on the first page leads here
            layer[i], up[i] = 1, 0
            results[0]["f"].append(i)
    fields = list(dict.fromkeys(r["field"] for r in results))
    counts = [sum(1 for v in layer.values() if v == k) for k in range(max(layer.values()) + 1)]
    number = {r["id"]: i for i, r in enumerate(results)}
    ids_u = lambda r, i: results[i]["id"]

    def href(module, b=None, e=None):
        return site["source"] + module.replace(".", "/") + ".lean" + (f"#L{b}-L{e}" if b else "")

    nodes, items, notes = [], {}, []
    for i, r in enumerate(results):
        kind, word = KIND[r["kind"]]
        paired = []
        for l in r["lean"]:
            if "full" not in l:
                continue
            d = ours[l["full"]]
            code = lines[d["module"]][d["from"] - 1:d["to"]]
            steps, last = [], 0
            for s in l.get("steps", []):
                at = []
                for key in ("from", "to"):
                    want = s.get(key, s["from"])
                    hit = [k for k, c in enumerate(code) if c.strip().startswith(want)]
                    if len(hit) != 1:
                        fault(r["id"], l["name"], f"the line “{want}” occurs {len(hit)} times")
                    at.append(d["from"] + (hit[0] if hit else 0))
                if at[1] < at[0] or at[0] < last:
                    fault(r["id"], l["name"], f"the step “{s['from']}” is out of order")
                last = at[0]
                steps.append({"lines": at, "claim": s["claim"]})
            paired.append({"name": l["full"].removeprefix("LangtonAnt."), "file": d["module"].replace(".", "/") + ".lean", "start": d["from"], "end": d["to"], "code": "\n".join(code),
                           "origin": "This library", "href": href(d["module"], d["from"], d["to"]), "index": d["id"], "reading": {"text": l["text"], "steps": steps or [{"lines": [d["from"], d["to"]], "claim": l["text"]}]}})
        c = r.get("credit")
        first = paired[0] if paired else None
        notes.append({"slug": r["id"], "title": (r["file"] + ".lean" if r["file"] else "All files"), "href": first["href"] if first else site["repository"]})
        nodes.append({"id": r["id"], "guide": {"number": i, "title": r["title"], "role": inline(r["role"], ids, r["id"]),
                      "uses": r.get("uses", {}), "usedBy": [q["id"] for q in results if r["id"] in q.get("uses", {})]},
                      "n": i, "k": "X" if i == 0 else kind, "d": site["first"]["label"] if i == 0 else f"{word} {i}", "t": r["title"], "fd": fields.index(r["field"]), "u": r["u"], "f": r["f"], "L": layer[i], "up": up.get(i),
                      "keywords": " ".join([p["name"] for p in paired] + [r["title"], r["file"] or ""]),
                      "origin": {"group": "note", "label": (c["who"] + (", " + c["year"] if c.get("year") else "")) if c else "This library", "description": c.get("note", "") if c else site["ownwork"] if i else "", **({"cite": c["link"]} if c and c.get("link") else {})}})
        items[r["id"]] = {"ti": html.escape(r["title"]), "st": paragraphs(r["statement"], ids, r["id"]), "pf": [{"html": f'<div class="expanded-text">{paragraphs(r["proof"], ids, r["id"])}</div>'}] if r.get("proof") else [],
                          "heading": r.get("heading", "Proof"), "paired": paired or None, "lean": []}
        if r["kind"] in ("theorem", "lemma") and not r.get("proof"):
            fault(r["id"], "has no proof text")
    told = {l["full"] for r in results for l in r["lean"] if "full" in l}
    silent = [n for n, d in ours.items() if d["kind"] == "theorem" and not d["private"] and n not in told and d["from"] != d["to"]]
    if silent and a.strict:
        fault("no text mentions", ", ".join(silent))

    # the browser of dependencies: the library in full, other libraries as links
    mods = sorted({d["module"] for d in declared})
    names = sorted(byid, key=lambda n: ("statement" not in byid[n], byid[n]["name"]))
    at = {n: k for k, n in enumerate(names)}
    origin = lambda m: "This library" if m.startswith("LangtonAnt") else "Mathlib" if m.startswith("Mathlib") else m.split(".")[0]
    archive = {"root": at[ours["LangtonAnt." + site["first"]["root"]]["id"]] if "LangtonAnt." + site["first"]["root"] in ours else 0,
               "mods": [[m, origin(m)] for m in mods], "files": {m: ["This library", s] for m, s in source.items()},
               "nodes": [[byid[n]["name"], mods.index(byid[n]["module"]), byid[n]["kind"], byid[n]["from"], byid[n]["to"],
                          [[at[k] for k in byid[n].get("statement", []) if k in at], [at[k] for k in byid[n].get("proof", []) if k in at and k not in byid[n].get("statement", [])], []]] for n in names]}
    for it in items.values():
        for p in it["paired"] or []:
            p["index"] = at[p["index"]]
    if wrong:
        sys.exit("\n".join(wrong))

    version = hashlib.sha256(json.dumps([items, source], sort_keys=True).encode()).hexdigest()[:12]
    out = Path(a.out)
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    data = {"site": {**{k: site[k] for k in ("title", "choose", "find", "intro", "help", "stamp", "provenance", "repository")}, "library": f"library.js?v={version}",
                     "routes": [t for t in site["routes"] if t[0] in ids]},
            "graph": {"title": site["title"], "artifact": {"repository": site["repository"], "commit": version}, "root": 0, "notes": notes, "fields": [{"name": f} for f in fields], "nodes": nodes, "deepest": len(counts) - 1, "counts": counts, "sources": {}},
            "note": {"items": items, "macros": {}}, "steps": {}, "notation": site["notation"], "report": {"mathlib": site["mathlib"]}}
    (out / "reading.js").write_text("window.READING = " + json.dumps(data, ensure_ascii=False).replace("</", "<\\/") + ";\n")
    (out / "library.js").write_text('window.LIBRARY = "' + base64.b64encode(gzip.compress(json.dumps(archive, ensure_ascii=False).encode(), mtime=0)).decode() + '";\n')
    page = (HERE / "index.html").read_text()
    for k, v in {"TITLE": site["title"], "DESCRIPTION": site["description"], "HOME": site["home"], "HOMETITLE": site["hometitle"], "REPOSITORY": site["repository"], "VERSIONS": site["versions"], "COUNT": f"{len(names):,}", "V": version}.items():
        page = page.replace(f"@{k}@", v)
    (out / "index.html").write_text(page)
    for f in ("reader.js", "reader.css"):
        shutil.copy(HERE / f, out / f)
    shutil.copytree(HERE / "assets", out / "assets")
    print(f"{len(results) - 1} results in {len(units)} files, {sum(len(r['lean']) for r in results)} Lean passages, {len(ours)} declarations of the library, {len(silent)} public theorems without a text, version {version}")


if __name__ == "__main__":
    main()
