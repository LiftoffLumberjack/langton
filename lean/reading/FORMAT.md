# The texts beside the code

One file `NAME.json` for each file `LangtonAnt/NAME.lean`. `reader/build.py` joins them with the Lean sources and stops with a message when something does not fit. Mathematics between `$ … $` (KaTeX). A link to another result is `[[id]]` or `[[id|words]]`.

```json
{
 "file": "Unbounded",
 "field": "Dynamics",
 "results": [
  {
   "id": "unbounded",
   "kind": "theorem",
   "title": "The ant leaves every box",
   "role": "One or two sentences: what this is good for in the whole library.",
   "statement": ["Paragraphs. Every argument and every hypothesis of the Lean statement appears here, and nothing more."],
   "proof": ["Paragraphs of the proof in plain mathematics."],
   "uses": {"parity": "Why the proof needs the other result, one sentence."},
   "credit": {"who": "L. A. Bunimovich and S. E. Troubetzkoy", "year": "1992", "link": "https://doi.org/10.1007/BF01049035", "note": "What is theirs and what is different here."},
   "lean": [
    {
     "name": "infinite_range_pos",
     "text": "One sentence on what exactly the Lean statement says.",
     "steps": [
      {"from": "have hex : ∃ k, cover k := by", "to": "exact hf.mem_toFinset.mpr ⟨n, rfl⟩", "claim": "What these lines prove, as mathematics."}
     ]
    }
   ]
  }
 ]
}
```

* `kind`: `theorem`, `lemma`, `definition`, `example`. A definition has no `proof`.
* `from` and `to` are the beginnings of two lines of the declaration (without the spaces in front). Each has to occur exactly once in it. `to` may be left out when the step is one line. The steps go through the declaration from top to bottom.
* `lean` lists the main declaration first, then the helpers that a reader wants to see.
* Not every small lemma needs a result of its own. Rule of thumb: 3 to 8 results for a file, and every public theorem occurs in some `lean` list.
* Easy English, short sentences, no words about how the files were made.
