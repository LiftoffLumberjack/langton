#!/usr/bin/env python3
"""Turn a finite ant start into a Lean proof using LangtonAnt.Spiral.

Run these examples from the lean folder of a checkout:
    python3 scripts/spiral.py ../data/certificates/9.json --name nine -o Example.lean
    lake env lean Example.lean
    python3 scripts/spiral.py '[[-2,1],[2,7],[3,4],[3,14],[4,4],[4,7],[4,11],[5,5],[5,8]]'
    python3 scripts/spiral.py start.json --certificate turns.json -o Custom.lean

The first example gives MyAnt.board_nine_not_eventuallyPeriodic.

A start is a JSON list of distinct pairs or an object with a "black" list.
The script translates the ant to the origin and rotates it to face north.
An optional ant pair and heading integer use 0 north, 1 east, 2 south, 3 west.
A project certificate without coordinates is matched by id against the public
entries of data/boards.json. Pass --boards to use a different catalog.
A supplied certificate can contain only the wall of Spiral.wall. A different
wall is rejected. Without a certificate this uses tools/fold.py to look for one.
The Python checks only select witnesses. Lean independently checks the emitted
data with decide +kernel. Do not treat generated text as a verified result.
"""

from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import textwrap

WALL = "RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"
MAX_ORBIT = 64


def checkout():
    """Find both root/scripts and root/lean/scripts checkouts."""
    for location in (Path(__file__).resolve().parent, Path.cwd()):
        for base in (location, *location.parents):
            if all((base / "tools" / f).is_file() for f in ("fold.py", "ant.py")):
                return base
    return None


ROOT = checkout()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_json(spec):
    """Accept an inline list, an object, a file name or standard input."""
    if spec == "-":
        return json.load(sys.stdin)
    if str(spec).lstrip().startswith(("[", "{")):
        return json.loads(spec)
    return json.loads(Path(spec).read_text(encoding="utf-8"))


def point(item, label):
    require(isinstance(item, list) and len(item) == 2
            and all(type(v) is int for v in item), f"{label} must be a pair of integers")
    return tuple(item)


def check_wall(obj):
    for key in ("wall", "WALL", "V", "wall_word"):
        if key in obj and obj[key] != WALL:
            raise ValueError(f"unsupported wall in {key}: Spiral.wall is {WALL}")


def start_and_certificate(raw, extra, catalog):
    """An integer black count is not a set of coordinates. Never infer one."""
    if isinstance(raw, list):
        raw = {"black": raw}
    require(isinstance(raw, dict), "expected a JSON list or object")
    if "segments" in raw:
        require(extra is None, "two different certificate inputs")
        extra = raw
    for obj in [raw, extra]:
        if obj is None:
            continue
        require(isinstance(obj, dict), "certificate must be a JSON object")
        check_wall(obj)
    if not isinstance(raw.get("black"), list):
        require(extra is not None and "id" in raw,
                "certificate needs black coordinates or an id in the public catalog")
        rows = read_json(catalog)["boards"]
        hits = [b for b in rows if str(b.get("id")) == str(raw["id"])
                and b.get("visibility") == "public"]
        require(len(hits) == 1, "no unique public start for this certificate id")
        raw = hits[0]
        check_wall(raw)
    xs = [point(q, "black square") for q in raw["black"]]
    require(xs, "at least one black square is needed")
    require(len(xs) == len(set(xs)), "duplicate black square")
    ox, oy = point(raw.get("ant", [0, 0]), "ant")
    heading = raw.get("heading", 0)
    require(type(heading) is int and 0 <= heading < 4, "heading must be in 0..3")
    xs = [(x - ox, y - oy) for x, y in xs]
    if extra is not None:
        extra = dict(extra)
        lx, ux = point(extra["band_x"], "band_x")
        ly, uy = point(extra["band_y"], "band_y")
        lx, ux, ly, uy = lx - ox, ux - ox, ly - oy, uy - oy
    for _ in range(heading):
        xs = [(-y, x) for x, y in xs]
        if extra is not None:
            # Negating [a,b) on the integer grid gives [1-b,1-a).
            lx, ux, ly, uy = 1 - uy, 1 - ly, lx, ux
    if extra is not None:
        extra.update(band_x=[lx, ux], band_y=[ly, uy])
    return {"black": xs, "ant": (0, 0), "heading": 0}, extra


def validate(board, cert, fold):
    """Filter candidates using the public test and two extra limits in Spiral.check."""
    for axis in ("band_x", "band_y"):
        lo, hi = point(cert[axis], axis)
        require(hi >= lo + 4, f"{axis} must span at least four squares")
    start = cert["from"]
    require(type(start) is int and start >= 0, "from must be a nonnegative integer")
    legs = cert["segments"]
    require(isinstance(legs, list) and legs, "expected nonempty segments")
    for leg in legs:
        require(isinstance(leg, dict), "invalid segment")
        check_wall(leg)
        a, k, joint = leg["a"], leg["k"], leg["word"]
        require(type(a) is int and a >= 1 and type(k) is int and k >= 0,
                "every wall needs positive copies and nonnegative growth")
        require(isinstance(joint, str) and re.fullmatch("[LR]*", joint) is not None,
                "each joint word must use only L and R")
    require(legs[0]["k"] > 0, "the first wall must grow")
    first = legs[0]["word"]
    require(len(first) >= len(WALL) and first[:len(WALL)] != WALL,
            "the first joint must differ from the wall within its first 32 turns")

    _, before, p, h = fold.walk(board["black"], board["ant"], board["heading"], start)
    turns = fold.walk(before, p, h, len(WALL))[0]
    observed = fold.letters(turns)
    require(observed == WALL,
            f"unsupported wall at step {start}: read {observed}, Spiral.wall needs {WALL}")
    facts = fold.check(board, cert)
    require(all(v % 4 == 0 for v in facts["shift"]), "lap shift must be divisible by 4")

    # Lean follows every discrepancy from its first folded image for at most 64 tests.
    _, after, _, _ = fold.walk(before, p, h, facts["lap"])
    bx, by = cert["band_x"], cert["band_y"]

    def image(z):
        return fold.fold1(z[0], bx), fold.fold1(z[1], by)

    pulled = {(i, j) for x, y in before for i in (x - 4, x, x + 4)
              for j in (y - 4, y, y + 4) if image((i, j)) == (x, y)}
    for z in after ^ pulled:
        q = image(z)
        for _ in range(MAX_ORBIT):
            r = image(q)
            if r == q:
                break
            q = r
        else:
            raise ValueError(f"fold orbit of {z} exceeds the Lean bound of {MAX_ORBIT}")
    return facts


def render_leg(leg):
    """Long strings are split into literal chunks so they are easy to diff."""
    chunks = textwrap.wrap(leg["word"], width=76) or [""]
    joint = " ++\n        ".join(f'"{chunk}"' for chunk in chunks)
    return f'    ⟨{leg["a"]}, {leg["k"]}, Spiral.letters\n      ({joint})⟩'


def render(xs, cert, name):
    """Only integer literals, verified L/R strings and a checked name enter Lean."""
    coords = textwrap.fill(", ".join(f"({x}, {y})" for x, y in xs),
                           width=78, subsequent_indent="    ", break_long_words=False,
                           break_on_hyphens=False)
    bounds = ", ".join(map(str, cert["band_x"] + cert["band_y"]))
    legs = ",\n".join(render_leg(s) for s in cert["segments"])
    return f"""module

public import LangtonAnt.Spiral

/-!
# A finite start with no eventual turn period

Generated by scripts/spiral.py. Coordinates are translated and rotated as needed
so that the ant faces north at the origin.
L means black and R means white. Lean checks the finite witness by kernel reduction.
-/

@[expose] public section

open LangtonAnt

namespace MyAnt

local notation "squares_{name}" =>
  ([{coords}] : List Square)

/-- The initial black squares. -/
def {name} : Finset Square := List.toFinset squares_{name}

/-- Number of distinct starting squares. -/
theorem card_{name} : {name}.card = {len(xs)} := by decide +kernel

private def route_{name} : Spiral :=
  ⟨{cert["from"]}, ⟨{bounds}⟩, [
{legs}]⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the finite walk and every track of the first double lap.
private theorem check_{name} : route_{name}.check squares_{name} = true := by
  decide +kernel

/-- This start has no eventual period in its turns. -/
theorem {name}_not_eventuallyPeriodic : ¬ EventuallyPeriodic (start {name}) := by
  exact Spiral.not_eventuallyPeriodic_toFinset route_{name} squares_{name} check_{name}

end MyAnt
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("start", help="JSON file, inline start or - for stdin")
    parser.add_argument("--certificate", help="use a supplied certificate instead of searching")
    parser.add_argument("--boards", default=(ROOT or Path.cwd()) / "data/boards.json",
                        help="public start catalog for a certificate with an id")
    parser.add_argument("--name", default="sample", help="suffix for the Lean name board_NAME")
    parser.add_argument("--limit", default=400_000, type=int,
                        help="search bound in steps, at least 40000")
    parser.add_argument("-o", "--output", default="-", help="new Lean file, default stdout")
    args = parser.parse_args()
    require(re.fullmatch("[a-zA-Z][a-zA-Z0-9_]*", args.name), "invalid Lean name suffix")
    raw = read_json(args.start)
    cert = read_json(args.certificate) if args.certificate else None
    board, cert = start_and_certificate(raw, cert, args.boards)

    require(ROOT is not None, "run from a checkout containing tools/fold.py and tools/ant.py")
    sys.path.insert(0, str(ROOT / "tools"))
    import fold
    require(fold.letters(fold.WALL) == WALL,
            f"unsupported wall in tools/fold.py: Spiral.wall is {WALL}")
    try:
        if cert is None:
            require(args.limit >= 40_000, "fold.search starts with 40000 steps")
            cert, _ = fold.search(board, limit=args.limit)
        validate(board, cert, fold)
    except fold.Rejected as err:
        raise ValueError(f"no certificate for Spiral.wall ({WALL}): {err}") from err

    source = render(board["black"], cert, "board_" + args.name)
    if args.output == "-":
        sys.stdout.write(source)
    else:
        with Path(args.output).open("x", encoding="utf-8") as out:
            out.write(source)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, ImportError, OverflowError) as err:
        sys.exit(f"spiral.py: {err}")
