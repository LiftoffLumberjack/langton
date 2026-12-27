# Thin walks of Langton's ant

Langton's ant walks on the infinite grid. On a white square it turns right, on a black square left, it flips the
colour of the square and goes one step forward. From the empty grid it ends on the *highway*: the walk repeats
itself for ever after 104 steps, moved along a diagonal. The question is from which other starts it does so, too.

There are infinitely many starts with at most `K` black squares. This package proves in Lean 4 that, for every
`K` and every bound `r` on how the walks spread, the question for all of them is answered by one program that always
ends.

## What thin means

Take all squares that the ant leaves on its walk. The walk is `r`-**thin** if one cannot choose more than `r` of them
with no two on a common diagonal, in either direction. A walk that stays near a few diagonals is thin. By
`thin_iff_repeats` below, a walk that never begins to repeat itself is not thin for any `r`.

## The theorems

| Lean | what it says |
|---|---|
| `test_iff` | for all `K` and `r` the program `test K r` says yes if and only if every start with at most `K` black squares has an `r`-thin walk that ends on the highway |
| `highway_of_test` | one yes, for any `r`, proves that the ant ends on the highway from every start with at most `K` black squares |
| `thin_iff_repeats` | a walk is thin for some `r` if and only if it repeats itself in the end, moved along a diagonal |
| `thin_of_highway` | every walk that ends on the highway is thin for some `r`, which depends on the start |

Proved as well, but not in `Challenge.lean`: `test_cases` (for each `K`, some start misses the highway, or the test
says yes for some `r`, or all starts end on the highway and no `r` is enough for all of them), `test_empty` (for `K = 0`
the test says yes for some `r`) and `test_zero` (for `r = 0` it always says no).

## What the theorems do not say

* **"No" can mean that `r` is too small.** It does not show that some start misses the highway.
* **They give no `r`.** For `K = 0` it is proved here that some `r` works. For `K ≥ 1` this package neither gives such
  an `r` nor proves that there is one.
* **The test cannot be run in practice.** It is a program, and it ends, but already for `K = r = 1` it would have to look
  at starts in a window whose side is a number with more than 30 digits. Only `r = 0`, where the answer is always no,
  is small enough.
* So the package does not decide the question for any `K ≥ 1`. It says that one bound `r` for all these starts would be
  enough. Whether there is one is open, and for larger `K` there may be none.

## Why it is true

1. In an `r`-thin walk every square is visited only a bounded number of times, and all but a few diagonal lines are
   crossed only a few times, in few different ways.
2. So far outside of the black squares there are two lines that the ant has crossed in exactly the same way. Without
   the strip between them the start is the same as before. So the walk is compared with itself at two times, and it
   repeats itself from then on. This gives a deadline.
3. If a start has a long gap between its black squares, then such a strip can be taken out of the gap, and a
   counterexample remains one. So starts of bounded size are enough.
4. A walk that repeats itself can be checked with a finite piece of it, for thinness and for the highway.

## Files

* `Challenge.lean`: all definitions and the statements, with `sorry` on purpose. This is the file to read. The numbers
  of the test stand there in one chain, from `few` to `limit`, directly before the test.
* `Solution.lean`: imports the proofs. `comparator.json` names the theorems that are compared.
* `ThinWalks/`: the proofs.

| file | content |
|---|---|
| `Defs` | the definitions of `Challenge.lean`, with the same text |
| `Walk`, `Trail`, `Period` | first facts, one period of the highway, the highway of the empty grid |
| `CutProof`, `Removal` | two halves of a walk are glued together; a strip is taken out |
| `Axes`, `Pumping`, `Gaps` | lines, gaps and traffic; counting; long gaps |
| `Visits`, `Lines` | step 1 |
| `Loops` | step 2 and `thin_iff_repeats` |
| `Reduction` | step 3 |
| `Test` | step 4 and `test_iff` |

* `tests/`: the axioms, small runs of the programs, and `test_iff` with its definitions written out.

## Check

The toolchain is in `lean-toolchain`. There are no dependencies, not even Mathlib.

```bash
lake build                       # less than a minute; the only warnings are the four `sorry`s of Challenge.lean
lake env lean tests/Axioms.lean  # the same for the other files in tests/
lake comparator --config comparator.json --paranoid
```

The comparator needs `bwrap` for its sandbox. The proofs use the axioms `propext`, `Quot.sound` and
`Classical.choice`, no `sorry` and no `native_decide`. For the program
`test` Lean lists `Classical.choice` too, but only because of proofs that belong to the comparison of squares and of
whole numbers; the computation never uses it.

Licence: MIT.
