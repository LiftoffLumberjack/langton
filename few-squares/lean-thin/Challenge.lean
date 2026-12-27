module

/-!
# Thin walks of Langton's ant: the statements

Langton's ant walks on the infinite grid. On a white square it turns right, on a black square left, it
flips the colour of the square and goes one step forward. From the empty grid it ends on the *highway*:
the walk repeats itself for ever after 104 steps, moved along a diagonal. The question is from which
other starts it does so, too.

This file says how the question can be put to a computer for **all** starts with at most `K` black
squares at once, although there are infinitely many of them. The price is a number `r` that bounds how
the walks spread: a walk is `r`-*thin* if among the squares that the ant leaves one cannot choose more
than `r` with no two on a common diagonal.

* `test_iff`: for all `K` and `r` a program `test K r` ends with yes or no. It says yes if and only if every
  start with at most `K` black squares has an `r`-thin walk that ends on the highway.
* `highway_of_test`: so one yes, for any `r`, proves the highway for all these starts.
* `thin_iff_repeats`: a walk is thin for some `r` if and only if it repeats itself in the end, moved along a
  diagonal.
* `thin_of_highway`: so every single walk that ends on the highway is thin for some `r`.

What the theorems do **not** say: a "no" can mean that some walk misses the highway, or only that `r` is too
small. Whether one `r` is enough for all starts with at most `K` black squares is not answered here.

Every definition that a statement uses is spelled out. This file states, `Solution.lean` proves. No
Mathlib is needed.
-/

public section

namespace ThinWalks

/-! ## The ant -/

/-- A square `(x, y)` of the infinite grid; north is `(0, 1)`, east is `(1, 0)`. -/
abbrev Square := Int × Int

/-- The unit step for the headings 0 north, 1 east, 2 south, 3 west. -/
@[expose] def unit : Fin 4 → Square
  | 0 => (0, 1)
  | 1 => (1, 0)
  | 2 => (0, -1)
  | 3 => (-1, 0)

/-- The sum of two squares as vectors. -/
@[expose] def plus (z v : Square) : Square := (z.1 + v.1, z.2 + v.2)

/-- The ant with its grid. -/
structure World where
  pos : Square
  dir : Fin 4
  black : Square → Bool

/-- One step: turn right on white and left on black, flip the colour of the square, go one step
forward. -/
@[expose] def step (a : World) : World :=
  let d := if a.black a.pos then a.dir + 3 else a.dir + 1
  ⟨plus a.pos (unit d), d, fun z => if z = a.pos then !a.black z else a.black z⟩

/-- `n` steps. -/
@[expose] def run : Nat → World → World
  | 0, a => a
  | n + 1, a => run n (step a)

/-- The start `S`: the ant on `(0, 0)`, facing north, the squares of the list `S` black, all other
squares white. -/
@[expose] def start (S : List Square) : World := ⟨(0, 0), 0, fun z => decide (z ∈ S)⟩

/-- The colour that the ant reads in step `n`, `true` for black. -/
@[expose] def reads (a : World) (n : Nat) : Bool := (run n a).black (run n a).pos

/-- The ant ends on the highway: from some step on it reads what the ant on the empty grid reads from
step 9,977 on. (There the colours repeat for ever after 104 steps, and the ant moves by `(-2, -2)`:
`reference_period` and `reference_moves` in `ThinWalks/Period.lean`.) -/
@[expose] def Highway (a : World) : Prop :=
  ∃ T, ∀ i, reads a (T + i) = reads (start []) (9977 + i)

/-! ## Thin walks -/

/-- No two of the squares lie on a common diagonal, in either direction. -/
abbrev Apart (L : List Square) : Prop :=
  (L.map fun z => z.1 + z.2).Nodup ∧ (L.map fun z => z.1 - z.2).Nodup

/-- The ant leaves the square `z` in one of the first `t` steps. -/
@[expose] def Left (a : World) (t : Nat) (z : Square) : Prop := ∃ n, n < t ∧ (run n a).pos = z

/-- Among the squares left in the first `t` steps one cannot choose more than `r` with no two on a
common diagonal. -/
@[expose] def ThinTo (r : Nat) (a : World) (t : Nat) : Prop :=
  ∀ L : List Square, Apart L → (∀ z ∈ L, Left a t z) → L.length ≤ r

/-- The walk from the start `S` is `r`-thin: this holds for every number of steps. -/
@[expose] def Thin (r : Nat) (S : List Square) : Prop := ∀ t, ThinTo r (start S) t

/-- From step `T` on the walk repeats itself after every `c` steps, moved by `v`. -/
@[expose] def Cycle (a : World) (T c : Nat) (v : Square) : Prop :=
  ∀ n, T ≤ n → (run (n + c) a).pos = plus (run n a).pos v ∧ (run (n + c) a).dir = (run n a).dir

/-! ## The numbers of the test

The test looks at finitely many starts and follows each one for finitely many steps. How many, this is
said by the numbers `size K r` and `limit K r`. They come from the numbers `K` and `r` by the following
chain of additions, multiplications and powers. No step of the chain needs a walk.

The comments say what the numbers mean in the proof, for a walk that is `r`-thin. *Line* means a
diagonal line between squares, and the *list* of a line says in which order, in which directions and at
which places the ant crosses it. -/

/-- Far from the exceptional lines a square is visited fewer times than this. -/
@[expose] def few (r : Nat) : Nat := 4 ^ r * 2

/-- Every square is visited fewer times than this. -/
@[expose] def most (r : Nat) : Nat := 4 ^ (r * (2 * r + 1)) * few r

/-- A line is crossed at most so many times, if it is not exceptional. -/
@[expose] def often (r : Nat) : Nat := 2 * r * few r

/-- In each direction at most so many lines are exceptional. -/
@[expose] def odd (r : Nat) : Nat := r * (2 * r + 2)

/-- Those lines of a gap that are crossed at most `often r` times have together at most so many different
kinds of crossings (heading and place). A gap is a run of neighbouring lines with no black square of the
start between them. -/
@[expose] def kinds (r : Nat) : Nat := 4 * r + odd r * often r

/-- `1 + W + ... + W ^ B`: so many lists have at most `B` entries, if there are `W` kinds of entries. -/
@[expose] def words (B W : Nat) : Nat := ((List.range (B + 1)).map fun j => W ^ j).sum

/-- If a gap has more lines than this, then a strip between two of them can be taken out, and a start
that is a counterexample remains one. -/
@[expose] def wide (r : Nat) : Nat := odd r + r + 2 + 2 * (r + 2) * words (often r) (kinds r)

/-- **The size.** The starts with at most `K` black squares `(x, y)` with `|x|, |y| ≤ size K r` decide the
question for all starts with at most `K` black squares. -/
@[expose] def size (K r : Nat) : Nat := 2 * K * (wide r + 2)

/-- Among so many neighbouring lines there are two with the same list and no exceptional line between
them. -/
@[expose] def room (r : Nat) : Nat := odd r + 2 * (odd r + 1) * words (often r) (4 * r) + 3

/-- When the ant is so far outside of all black squares of the start, the walk has begun to repeat
itself. -/
@[expose] def margin (r : Nat) : Nat := room r + room r * often r

/-- If the values `x + y` and `x - y` of the black squares and of `(0, 0)` lie in two intervals of total
length `L`, then the walk has begun to repeat itself before this step. -/
@[expose] def deadline (r L : Nat) : Nat := r * (L + 4 * margin r + 2) * most r + 1

/-- **The number of steps** that the test looks at: `r` further rounds after the deadline. -/
@[expose] def limit (K r : Nat) : Nat := (r + 1) * deadline r (8 * size K r)

/-! ## The test

`test` is a program and not a logical trick. It is made of loops through finite lists (`List.all`,
`List.any`) and of comparisons of whole numbers and colours. Every loop has a length that is known
before it begins, so the program ends for all `K` and `r`. No line of it asks whether a statement on
infinitely many steps or starts is true, and Lean compiles it without the word `noncomputable`.
(`#print axioms test` does list `Classical.choice`. It occurs only in proofs that belong to the comparison of
squares and of whole numbers, and the computation never uses it. To run the test for `r ≥ 1` is hopeless,
because the numbers above are far too large.) -/

/-- All lists with at most `n` entries from the list `M`. -/
@[expose] def lists {μ : Type} (M : List μ) : Nat → List (List μ)
  | 0 => [[]]
  | n + 1 => [] :: M.flatMap fun m => (lists M n).map (m :: ·)

/-- All squares with both coordinates between `-L` and `L`. -/
@[expose] def squares (L : Nat) : List Square :=
  (List.range (2 * L + 1)).flatMap fun i : Nat =>
    (List.range (2 * L + 1)).map fun j : Nat => ((i : Int) - L, (j : Int) - L)

/-- The squares that the ant leaves in the first `t` steps, one after the other. -/
@[expose] def leftSquares (S : List Square) (t : Nat) : List Square :=
  (List.range t).map fun n => (run n (start S)).pos

/-- Try all lists of at most `r + 1` of these squares: does every list without two squares on a common
diagonal have at most `r` entries? -/
@[expose] def thinCheck (r : Nat) (S : List Square) (t : Nat) : Bool :=
  (lists (leftSquares S t) (r + 1)).all fun L => !decide (Apart L) || decide (L.length ≤ r)

/-- Try all `T < N`: does the ant read the colours of the highway from step `T` on, for `105 N` steps? -/
@[expose] def highwayCheck (S : List Square) (N : Nat) : Bool :=
  (List.range N).any fun T => (List.range (105 * N)).all fun i =>
    reads (start S) (T + i) == reads (start []) (9977 + i)

/-- **The test.** Try all starts with at most `K` black squares of the window: do both checks say yes? -/
@[expose] def test (K r : Nat) : Bool :=
  (lists (squares (size K r)) K).all fun S =>
    thinCheck r S (limit K r) && highwayCheck S (limit K r)

/-! ## The statements -/

/-- **A test that always answers.** For all numbers `K` and `r`: the program `test K r` says yes if and only
if every start with at most `K` black squares has an `r`-thin walk that ends on the highway. The left side is
a finite computation, the right side speaks of infinitely many starts and of infinite walks. -/
theorem test_iff (K r : Nat) :
    test K r = true ↔ ∀ S : List Square, S.length ≤ K → Thin r S ∧ Highway (start S) := by
  sorry

/-- If the test says yes for some `r`, then the ant ends on the highway from every start with at most `K`
black squares. -/
theorem highway_of_test (K r : Nat) (yes : test K r = true) (S : List Square) (few : S.length ≤ K) :
    Highway (start S) := by
  sorry

/-- **Thin means the same as repeating in the end.** The walk from `S` is `r`-thin for some `r` if and only if
there are `T` and `c > 0` such that from step `T` on it repeats itself after every `c` steps, moved by a vector
`(j, j)` or `(j, -j)` with `j ≠ 0`. The period `c` need not be 104. -/
theorem thin_iff_repeats (S : List Square) : (∃ r, Thin r S) ↔
    ∃ T c j, 0 < c ∧ j ≠ 0 ∧ (Cycle (start S) T c (j, j) ∨ Cycle (start S) T c (j, -j)) := by
  sorry

/-- Every walk that ends on the highway is thin for some `r`. The number `r` depends on the start. -/
theorem thin_of_highway (S : List Square) (h : Highway (start S)) : ∃ r, Thin r S := by
  sorry

end ThinWalks
