# LangtonAnt

A Lean 4 library on Langton's ant, on top of Mathlib.

**[Read the proofs in layers](https://nasqret.github.io/langton/lean/)**: each result in plain mathematics beside its Lean proof, step by step. This page belongs to [Langton's ant without a highway](https://nasqret.github.io/langton/).

The ant stands on a square of an endless grid. On a white square it turns right, on a black one left. It changes the colour of the square and goes one square ahead. On the empty grid it walks wildly for 9,977 steps and then builds a straight road for ever, the *highway*.

## What is proved

| Theorem | In words | File |
|---|---|---|
| `exists_not_eventuallyPeriodic` | For every n ≥ 9 some start with exactly n black squares never builds a highway | `EveryNumber` |
| `Spiral.not_eventuallyPeriodic` | A finite certificate for a growing spiral | `Spiral` |
| `infinite_range_pos` | From no start, finite or not, does the ant stay in a bounded area | `Unbounded` |
| `step_bijective`, `step_periodicPts` | Every step can be undone, and no state ever comes back | `Reverse`, `Unbounded` |
| `Highway.of_check` | A finite certificate for a highway of any period | `Highway` |
| `empty_onset`, `readsBlack_empty_add` | On the empty grid the highway begins at step 9,977 and not earlier | `EmptyGrid` |
| `endsOnHighway_of_check` | One computation proves that a start ends on the known highway | `KnownHighway` |
| `eventuallyPeriodic_iff_exists_highway` | The turns repeat from some step on exactly when the ant ends on a highway of some period | `Period` |
| `Highway.black_gain_lower_bound` | A highway from finitely many black squares gains 4k black squares per period, at least twice its shift along each axis | `Growth` |

The library has no `sorry`, no compiled code (`native_decide`) and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. The long walks are computed by Lean's kernel.

If you want to check only the statements, read `Challenge.lean`: about 120 lines with every definition that the main theorems need. The proofs are left out there on purpose (`sorry`), and the library does not import this file. `Solution.lean` leads to the proofs, and `comparator.json` lists the seven theorems for Lean's comparator. `formalization.yaml` holds the sources and the scope, in the [format of the Mathlib Initiative](https://github.com/mathlib-initiative/formalization.yaml).

## How to use it

In your `lakefile.toml`:

```toml
[[require]]
name = "LangtonAnt"
git = "https://github.com/nasqret/langton"
subDir = "lean"
rev = "main"
```

```lean
import LangtonAnt
open LangtonAnt

/-- The ant with one black square to the east. -/
def myStart : State := start {(1, 0)}

example : ¬ (Set.range fun n => (step^[n] myStart).pos).Finite := infinite_range_pos myStart
```

**Your start ends on the usual highway.** Give the black squares and a step at which the ant is on the highway, in the same phase as step 9977 on the empty grid. One of any 104 consecutive steps on the highway has this phase, and Lean finds it:

```lean
#eval ((List.range 104).map (· + 2700)).find? (checkKnownHighway [(1, 0)])   -- some 2778

theorem myStart_highway : EndsOnHighway (start {(1, 0)}) := by
  simpa using endsOnHighway_of_check [(1, 0)] 2778 (by decide +kernel)
```

By `EndsOnHighway.exists_highway` such a walk repeats every 104 steps from some step on, two squares farther along each axis. For walks of many thousand steps write `set_option maxRecDepth 1000000 in` before the theorem.

**Your start never builds a highway.** Work in the folder `lean` of a clone of this repository and build the library first:

```sh
lake exe cache get && lake build
python3 scripts/spiral.py '[[-2,1],[2,7],[3,4],[3,14],[4,4],[4,7],[4,11],[5,5],[5,8]]' --name mine -o Mine.lean
lake env lean Mine.lean
```

The script looks for a certificate and writes the Lean file `Mine.lean` (it never overwrites a file). Lean then checks it with `Spiral.not_eventuallyPeriodic`, in about a minute and with 6 GB. The script knows one kind of spiral: the straight parts repeat the 32 turns of `Spiral.wall`, and each lap goes four squares farther out on every side. If it finds nothing, that proves nothing.

**A highway of another period.** Choose a region of squares, prove that it is closed under the shift, compute with `Run.checkHighway`, and apply `Highway.of_check`. `KnownHighway.region` in `KnownHighway.lean` is an example. If a check gives `false` at some step, that proves nothing.

**What "never builds a highway" means.** `EventuallyPeriodic` says that the turns repeat from some step on. By `eventuallyPeriodic_iff_exists_highway` this happens exactly when the walk ends on a highway, that is, repeats with a fixed nonzero shift. A start that never builds a highway is one whose turns never begin to repeat.

**Walks inside Lean.** `Run` computes a walk and `Run.state_walk` leads back to `step^[n]`. `Packed` is faster for long walks inside a square of side 128.

The library uses Lean 4.37.1 and Mathlib v4.37.1. To build it: `lake exe cache get`, then `lake build`. The four files with explicit starts (`Nine` to `Twelve`) take about half a minute and 6 GB each; on a computer with 16 GB build with `LEAN_NUM_THREADS=2 lake build`.

## Who found what

The theorems belong to many people. The first finite start without a highway is by Benjamin Gundersen ([paper](https://hexagonmath.org/abs/2612.04270v1), 741 black squares, with a Lean proof). The starts used here are by Bartosz Naskręcki (`Examples.nine`), offroad-ant (`Examples.ten`, `Examples.eleven`) and Peiyuan Cai (`Examples.twelve`). Leonid Bunimovich and Serge Troubetzkoy proved in 1992 that the ant visits infinitely many squares. Each file names its sources. The files here are written anew.

## The reading page

`reader/` makes the page from three things: the Lean files, the texts in `reading/`, and what Lean itself reports about lines and dependencies. It stops when a name, a line or a link in a text no longer fits the code. Whether a sentence says what the theorem says, only a reader can check. You can use it for your own library: the texts follow the method of [readback](https://github.com/nasqret/readback), and `reading/FORMAT.md` explains the format.

```sh
lake env lean reader/Deps.lean > reader/deps.jsonl
python3 reader/build.py --strict
```

## How it was made

Coordinated by Bartosz Naskręcki. The Lean files, the texts and the reviews were written by AI agents (Claude Code and OpenAI Codex). Every file was reviewed by a second agent with the [rubrics of Tau Ceti](https://github.com/TauCetiProject/TauCetiReview). No person has reviewed the library yet.

## Contributing

Contributions are welcome, but they are accepted only after a thorough review: of the statement, the proof, the fit with the library, the text and the credit. [CONTRIBUTING.md](CONTRIBUTING.md) says what the review looks at. Small corrections need no preparation: open an issue in this repository.

## Licence

Apache 2.0, like Mathlib. The reader in `reader/` is under the BSD Zero Clause License, except KaTeX and the fonts in `reader/assets`, which keep their own licences (the texts are beside them).
