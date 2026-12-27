# Contributing to the Lean library

Contributions are welcome, and the bar is high. **Nothing is accepted before it has passed a thorough review**, whoever or whatever wrote it. A review can take several rounds, and it can end with a no.

Before you start on something larger, write in the [open thread](https://github.com/nasqret/langton/issues/1) what you want to prove. That saves you work if somebody has it already or if it does not fit.

## What belongs here

* results that others need: general facts about the ant, certificates, methods;
* theorems that answer an open question or bring a new method;
* shorter or clearer proofs of what is here.

A result that follows directly from what is already in the library does not need a file of its own. One more start with a long computation is better kept in your own repository. The library helps you to prove it there.

## Adding a file

1. Put `public import LangtonAnt.YourFile` into `LangtonAnt.lean`.
2. Write `reading/YourFile.json` and add `YourFile` to `files` in `reader/site.json`.
3. Build, renew the list of declarations, and check the page:

```sh
lake build LangtonAnt
lake env lean reader/Deps.lean > reader/deps.jsonl
python3 reader/build.py --strict
```

## What the review looks at

1. **The statement.** It says in Lean exactly what the words say. It is as general as is natural, and no assumption is hidden in a definition.
2. **The proof.** It builds with the versions of Lean and Mathlib used here, without warnings, without `sorry`, without `native_decide`, and with no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
3. **The fit.** It uses the definitions of the library and does not repeat what Mathlib or the library has. Names, comments and style follow Mathlib. Long proofs are cut into lemmas that can be used again.
4. **The text.** Every public theorem has a text for the reading page, in plain mathematics and with steps that point to the right lines ([format](reading/FORMAT.md)). `python3 reader/build.py --strict` must pass.
5. **The credit.** The file names who found the result first, with a link, and says what AI tools were used for. You agree to the Apache 2.0 licence.

The automatic check on a pull request covers only a part of points 2 and 4. If it is green, the review can begin; it does not replace it.

## Small corrections

A wrong credit, a wrong date, an unclear sentence: just open an issue or write in the thread. These need no preparation, and we are grateful for them.
