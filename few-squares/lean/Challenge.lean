module

/-!
# Surgery for Langton's ant: the statements

Every definition that a statement uses is spelled out here. `Challenge.lean` states,
`Solution.lean` proves. No Mathlib is needed.

The article (Section numbers in the comments) shows by computer that the ant ends on the
highway from every start with at most four black squares. This file states the lemmas that
let one walk speak for infinitely many starts. The computation itself is not formalized.
-/

public section

namespace AntSurgery

/-! ## The ant -/

/-- A square `(x, y)`; north is `(0, 1)`, east is `(1, 0)`. -/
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

/-- One step: right on white, left on black, flip the square, one step forward. -/
@[expose] def step (a : World) : World :=
  let d := if a.black a.pos then a.dir + 3 else a.dir + 1
  ⟨plus a.pos (unit d), d, fun z => if z = a.pos then !a.black z else a.black z⟩

/-- `n` steps. -/
@[expose] def run : Nat → World → World
  | 0, a => a
  | n + 1, a => run n (step a)

/-- The ant on `(0, 0)`, facing north, with the black squares `S`. -/
@[expose] def start (S : List Square) : World := ⟨(0, 0), 0, fun z => decide (z ∈ S)⟩

/-- The colour that the ant reads in step `n`, `true` for black. -/
@[expose] def reads (a : World) (n : Nat) : Bool := (run n a).black (run n a).pos

/-- The ant ends on the highway: from some step on it reads what the ant on the empty grid reads
from step 9,977 on. -/
@[expose] def Highway (a : World) : Prop :=
  ∃ T, ∀ i, reads a (T + i) = reads (start []) (9977 + i)

/-- **The highway of the empty grid.** From step 9,977 on the colours repeat after 104 steps. -/
theorem reference_period (i : Nat) :
    reads (start []) (9977 + 104 + i) = reads (start []) (9977 + i) := sorry

/-- And 104 steps later the ant has the same heading and stands two squares further west and south. -/
theorem reference_moves (i : Nat) :
    (run (9977 + 104 + i) (start [])).pos = plus (run (9977 + i) (start [])).pos (-2, -2) ∧
      (run (9977 + 104 + i) (start [])).dir = (run (9977 + i) (start [])).dir := sorry

/-! ## The tree of starts (Section 2) -/

/-- The walk stands on `z` in step `n` for the first time. -/
@[expose] def First (a : World) (z : Square) (n : Nat) : Prop :=
  (run n a).pos = z ∧ ∀ m, m < n → (run m a).pos ≠ z

/-- The square `q` is new for the start `S`: it is not in `S`, and the walk from `S` visits it for the
first time after all squares of `S`. -/
@[expose] def New (S : List Square) (q : Square) : Prop :=
  q ∉ S ∧ ∃ n, First (start S) q n ∧ ∀ z ∈ S, ∃ m, m < n ∧ First (start S) z m

/-- The starts that are found by going down the tree. The root is the empty grid, and a child has one
new square more. -/
inductive InTree : List Square → Prop
  | root : InTree []
  | child {S : List Square} {q : Square} : InTree S → New S q → InTree (S ++ [q])

/-- **Section 2, after Lemma 2.1.** To know that the ant ends on the highway from every start with at most
`K` black squares, it is enough to know this for the starts of the tree. In these every square is
visited, and in the order in which they were added. -/
theorem tree_highway (K : Nat) (known : ∀ p, InTree p → p.length ≤ K → Highway (start p)) (S : List Square)
    (small : S.length ≤ K) : Highway (start S) := sorry

/-! ## Lines and crossing lists (Section 3) -/

/-- The value of a square along the axis `a = x + y`. -/
@[expose] def val (z : Square) : Int := z.1 + z.2

/-- Step `n` crosses the line `w`: it goes from `a ≤ w - 1` to `a ≥ w` or back. -/
@[expose] def Crosses (a : World) (w : Int) (n : Nat) : Prop :=
  ¬(val (run n a).pos < w ↔ val (run (n + 1) a).pos < w)

instance (a : World) (w : Int) (n : Nat) : Decidable (Crosses a w n) :=
  inferInstanceAs (Decidable (¬ _))

/-- What the crossing list records: the heading of the crossing and `x - y` of the square left. -/
@[expose] def mark (a : World) (n : Nat) : Fin 4 × Int :=
  ((run (n + 1) a).dir, (run n a).pos.1 - (run n a).pos.2)

/-- The crossings of the line `w` in the first `n` steps, in their order. -/
@[expose] def crossings (a : World) (w : Int) (n : Nat) : List (Fin 4 × Int) :=
  ((List.range n).filter fun i => decide (Crosses a w i)).map (mark a)

/-! ## Taking a strip out, or repeating it -/

/-- The value of a square along an axis with a direction. The signs `s, t` are 1 or -1:
`1, 1` is `x + y`, `1, -1` is `x - y`, and `-1, -1` and `-1, 1` count the same axes backwards. -/
@[expose] def along (s t : Int) (z : Square) : Int := s * z.1 + t * z.2

/-- Step `n` crosses the line `w`: it goes from a value `≤ w - 1` to a value `≥ w` or back. -/
@[expose] def CrossesAlong (a : World) (s t w : Int) (n : Nat) : Prop :=
  ¬(along s t (run n a).pos < w ↔ along s t (run (n + 1) a).pos < w)

instance (a : World) (s t w : Int) (n : Nat) : Decidable (CrossesAlong a s t w n) :=
  inferInstanceAs (Decidable (¬ _))

/-- The crossing list of the line `w` in the first `n` steps. An entry records the heading of the crossing
and the value of the square left along the other axis. -/
@[expose] def crossingsAlong (a : World) (s t w : Int) (n : Nat) : List (Fin 4 × Int) :=
  ((List.range n).filter fun i => decide (CrossesAlong a s t w i)).map fun i =>
    ((run (i + 1) a).dir, along s (-t) (run i a).pos)

/-- The lists of the lines `w` and `w'` are finite and equal. -/
@[expose] def SameListAlong (a : World) (s t w w' : Int) : Prop :=
  ∃ N, ∀ n, N ≤ n → crossingsAlong a s t w n = crossingsAlong a s t w N ∧
    crossingsAlong a s t w' n = crossingsAlong a s t w' N ∧
      crossingsAlong a s t w N = crossingsAlong a s t w' N

/-- The strip of the values `w, …, w + 4k - 1` contains no black square of the start. -/
@[expose] def EmptyAlong (S : List Square) (s t w : Int) (k : Nat) : Prop :=
  ∀ z ∈ S, ¬(w ≤ along s t z ∧ along s t z < w + 4 * k)

/-- Every square with a value `≥ w` moves by `j (2s, 2t)`, which adds `4j` to its value. -/
@[expose] def shiftAlong (s t w j : Int) (z : Square) : Square :=
  if w ≤ along s t z then plus z (2 * s * j, 2 * t * j) else z

/-- The start with `m` copies of the strip instead of one. For `m = 0` the strip is taken out. -/
@[expose] def copiesAlong (S : List Square) (s t w : Int) (k m : Nat) : List Square :=
  S.map (shiftAlong s t w (((m : Int) - 1) * k))

/-- **Lemma 3.1.** Take a strip along one of the two axes, and count in the direction in which the ant
stands below it. Let its two lines `w` and `w + 4k` have the same finite crossing list, and let no black
square of the start lie in the strip. Then all starts with any number of copies of the strip, none
included, have the same end: the ant ends on the highway from one of them if and only if it does so
from all. -/
theorem strip_along (S : List Square) (s t : Int) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (w : Int)
    (k : Nat) (below : 0 < w) (free : EmptyAlong S s t w k)
    (same : SameListAlong (start S) s t w (w + 4 * k)) (m : Nat) :
    Highway (start (copiesAlong S s t w k m)) ↔ Highway (start S) := sorry

/-! ## Clean values (Section 4) -/

/-- The steps `i, …, j - 1` repeat after 104 steps, moved by `s (2, 2)`; `s` is 1 or -1. -/
@[expose] def Passage (a : World) (s : Int) (i j : Nat) : Prop :=
  ∀ n, i ≤ n → n + 104 < j →
    (run (n + 104) a).pos = plus (run n a).pos (2 * s, 2 * s) ∧ (run (n + 104) a).dir = (run n a).dir

/-- The value `c` is clean: every step on a square with this value lies in a passage that begins at
least 104 steps before it and ends at least 104 steps after it. -/
@[expose] def Clean (a : World) (c : Int) : Prop :=
  ∀ n, val (run n a).pos = c →
    ∃ s : Int, (s = 1 ∨ s = -1) ∧ ∃ i j, i + 104 ≤ n ∧ n + 104 < j ∧ Passage a s i j

/-- **Lemma 4.1.** Clean values give equal lists. The lists may be infinite, so the statement is: for
every `m` the first `m` entries agree from some moment on. (In between one list can be ahead.) -/
theorem clean (S : List Square) (w : Int) (k : Nat)
    (h : ∀ c, w - 1 ≤ c → c ≤ w + 4 * k → Clean (start S) c) (m : Nat) :
    ∃ N, ∀ n, N ≤ n →
      (crossings (start S) w n).take m = (crossings (start S) (w + 4 * k) n).take m := sorry

/-! ## Nodes with fewer squares (Section 6) -/

/-- After `n` steps the ant stands in the part `x ≤ a ≤ y`. -/
@[expose] def Inside (a : World) (x y : Int) (n : Nat) : Prop :=
  x ≤ val (run n a).pos ∧ val (run n a).pos ≤ y

/-- Step `n` enters the part `x ≤ a ≤ y`; a visit begins. -/
@[expose] def Enters (a : World) (x y : Int) (n : Nat) : Prop :=
  ¬Inside a x y n ∧ Inside a x y (n + 1)

instance (a : World) (x y : Int) (n : Nat) : Decidable (Enters a x y n) :=
  inferInstanceAs (Decidable (¬(_ ∧ _) ∧ _ ∧ _))

/-- The number of the visit to which step `n` belongs: so many visits have begun with the steps
`0, …, n`. -/
@[expose] def visit (a : World) (x y : Int) (n : Nat) : Nat :=
  ((List.range (n + 1)).filter fun i => decide (Enters a x y i)).length

/-- The crossing list of the line `w` in the first `n` steps, with the numbers of the visits. -/
@[expose] def numbered (a : World) (x y w : Int) (n : Nat) : List (Nat × Fin 4 × Int) :=
  ((List.range n).filter fun i => decide (Crosses a w i)).map fun i => (visit a x y i, mark a i)

/-- The lists of the lines `w` and `w'` agree with the numbers of the visits, and they are finite. -/
@[expose] def SameVisits (a : World) (x y w w' : Int) : Prop :=
  ∃ N, ∀ n, N ≤ n → numbered a x y w n = numbered a x y w N ∧ numbered a x y w' n = numbered a x y w' N ∧
    numbered a x y w N = numbered a x y w' N

/-- The retreat of the part is at most `r`: from any step of a visit to any later one the ant falls
back by at most `r` values, against the direction in which it came in. Here step `e` enters, and the
ant is inside at the times `e + 1, …, m`. -/
@[expose] def Retreat (a : World) (x y : Int) (r : Nat) : Prop :=
  ∀ e n m, Enters a x y e → e < n → n ≤ m → (∀ i, e < i → i ≤ m → Inside a x y i) →
    (val (run e a).pos < x → val (run n a).pos - r ≤ val (run m a).pos) ∧
      (y < val (run e a).pos → val (run m a).pos ≤ val (run n a).pos + r)

/-- **Lemma 6.1.** A new square `q` with the value `c` can be met in the middle of a visit to the part
`x ≤ a ≤ y`. If two lines have equal lists, visit by visit, and lie at least the retreat `r` below `q`, then both
have been crossed equally often at every moment when the ant stands on the value `c`. -/
theorem retreat (S : List Square) (x y w w' c : Int) (r t : Nat) (out : ¬(x ≤ 0 ∧ 0 ≤ y))
    (lines : x ≤ w ∧ x ≤ w') (below : w ≤ c - r ∧ w' ≤ c - r)
    (same : SameVisits (start S) x y w w') (falls : Retreat (start S) x y r)
    (here : val (run t (start S)).pos = c) (part : x ≤ c ∧ c ≤ y) :
    (crossings (start S) w t).length = (crossings (start S) w' t).length := sorry

section

variable {G : Type}

/-- The lengths that a node stands for. Gap `i` may lose at most `lose i` periods, in multiples of
`by_ i`, and every entry `(I, m)` of `limits` says that the gaps of the set `I` together lose at most
`m` periods. The gaps are the elements of `G`. -/
structure Lengths (G : Type) where
  lose : G → Nat
  by_ : G → Nat
  limits : List (List G × Int)

/-- The start in which each gap `i` loses `x i` periods belongs to the node. -/
@[expose] def Lengths.Has (A : Lengths G) (x : G → Int) : Prop :=
  (∀ i, x i ≤ A.lose i ∧ (A.by_ i : Int) ∣ x i) ∧ ∀ l ∈ A.limits, (l.1.map x).sum ≤ l.2

/-- The lists in the limits are nonempty sets: no gap is named twice. -/
@[expose] def Lengths.Sets (A : Lengths G) : Prop := ∀ l ∈ A.limits, l.1.Nodup ∧ l.1 ≠ []

variable [DecidableEq G]

/-- What the gaps of `I` other than `i` may lose together, if one looks at each of them alone. -/
@[expose] def Lengths.others (A : Lengths G) (I : List G) (i : G) : Int :=
  ((I.filter fun j => decide (j ≠ i)).map fun j => (A.lose j : Int)).sum

/-- The definition of a fair node. -/
@[expose] def Lengths.Fair (A : Lengths G) : Prop :=
  ∀ l ∈ A.limits, ∀ i ∈ l.1, A.others l.1 i ≤ l.2

/-- The set `I` without the gap `i`, as a set of the gaps that are left. -/
@[expose] def without (i : G) (I : List G) : List { j : G // j ≠ i } :=
  I.filterMap fun j => if h : j ≠ i then some ⟨j, h⟩ else none

/-- The node with gap `i` closed at the length that loses `q` periods. The other gaps keep what they
may lose. A common limit of `i` and others becomes a limit of the others and is smaller by `q`; a
limit for `i` alone goes. -/
@[expose] def Lengths.close (A : Lengths G) (i : G) (q : Nat) : Lengths { j : G // j ≠ i } where
  lose j := A.lose j.1
  by_ j := A.by_ j.1
  limits := (A.limits.filter fun l => decide (l.1 ≠ [i])).map fun l =>
    (without i l.1, if i ∈ l.1 then l.2 - q else l.2)

/-- The closed node stands for exactly the starts of the node in which gap `i` loses `q` periods. -/
theorem close_has (A : Lengths G) (sets : A.Sets) (i : G) (q : Nat) (steps : A.by_ i ∣ q)
    (most : q ≤ A.lose i)
    (alone : ∀ l ∈ A.limits, l.1 = [i] → (q : Int) ≤ l.2) (x : G → Int) (hx : x i = q) :
    (A.close i q).Has (fun j => x j.1) ↔ A.Has x := sorry

/-- **Fair limits, part 1, the start.** Let a node be fair and let `q` be a multiple of `u i`, at most
as large as what gap `i` may lose. If gap `i` loses `q` periods and the other gaps have the lengths of
the node itself, this is a start of the node, unless a limit for gap `i` alone forbids it. -/
theorem fair_start (A : Lengths G) (sets : A.Sets) (fair : A.Fair) (i : G) (q : Nat)
    (steps : A.by_ i ∣ q) (most : q ≤ A.lose i) (alone : ∀ l ∈ A.limits, l.1 = [i] → (q : Int) ≤ l.2) :
    A.Has fun j => if j = i then (q : Int) else 0 := sorry

/-- **Lemma 6.3 (1).** If a node is fair and one of its gaps is closed at a length that it may have, then the
node with the other gaps is fair again. -/
theorem fair_close (A : Lengths G) (sets : A.Sets) (fair : A.Fair) (i : G) (q : Nat)
    (most : q ≤ A.lose i) : (A.close i q).Fair := sorry

/-- The same node, seen from a start whose gaps are longer by `e i` periods. -/
@[expose] def Lengths.longer (A : Lengths G) (e : G → Nat) : Lengths G where
  lose i := A.lose i + e i
  by_ := A.by_
  limits := A.limits.map fun l => (l.1, l.2 + (l.1.map fun i => (e i : Int)).sum)

/-- The number `d i`: the largest of 0 and of what the other gaps of a common limit with `i` may lose
beyond this limit. -/
@[expose] def Lengths.need (A : Lengths G) (i : G) : Int :=
  ((A.limits.filter fun l => decide (i ∈ l.1)).map fun l => A.others l.1 i - l.2).foldr max 0

/-- **Lemma 6.3 (2).** A node becomes fair if the gaps of its start are made longer by enough: gap `i` by a
multiple of its step that is at least `need i`. The new node stands for the same starts as the old one.
If no step is 0, there are always such multiples. -/
theorem fair_longer (A : Lengths G) (sets : A.Sets) (e : G → Nat) (steps : ∀ i, A.by_ i ∣ e i)
    (enough : ∀ i, A.need i ≤ e i) :
    (A.longer e).Fair ∧ ∀ x, (A.longer e).Has (fun i => x i + e i) ↔ A.Has x := sorry

end

/-! ## The books (Section 7) -/

/-- One settled family: some numbers are fixed, the others run in steps from a first value, and some
sums of them have a lower limit. -/
structure Family (n : Nat) where
  first : Fin n → Nat
  /-- The step; 0 means that the number is fixed. -/
  by_ : Fin n → Nat
  limits : List (List (Fin n) × Nat)

/-- The points of a family. -/
@[expose] def Family.Has {n : Nat} (A : Family n) (x : Fin n → Nat) : Prop :=
  (∀ a, ∃ t, x a = A.first a + t * A.by_ a) ∧ ∀ l ∈ A.limits, l.2 ≤ (l.1.map x).sum

/-- **Lemma 7.1.** Finitely many points decide whether one family lies in the union of others. -/
theorem box {n : Nat} (R : Family n) (As : List (Family n)) (B U : Fin n → Nat)
    (pos : ∀ a, 0 < U a)
    (steps : ∀ A ∈ R :: As, ∀ a, A.by_ a ∣ U a ∨ A.by_ a = 0)
    (firsts : ∀ A ∈ R :: As, ∀ a, A.first a ≤ B a ∧ (A.by_ a = 0 → A.first a < B a))
    (limits : ∀ A ∈ R :: As, ∀ l ∈ A.limits, ∀ a ∈ l.1, l.2 ≤ B a)
    (all : ∀ x, (∀ a, x a < B a + U a) → R.Has x → ∃ A ∈ As, A.Has x) :
    ∀ x, R.Has x → ∃ A ∈ As, A.Has x := sorry

/-! ## The end of a walk (Section 8) -/

/-- **Lemma 8.1.** Three periods of the highway far away from everything that the ant has visited before, and from the
black squares of the start that it has not visited by the end of these periods: then the ant stays on it. -/
theorem ending (S : List Square) (T p : Nat)
    (turns : ∀ i, i < 312 → reads (start S) (T + i) = reads (start []) (9977 + p + i))
    (s : Int) (axis : s = 1 ∨ s = -1) (u : Square → Int)
    (which : u = (fun z => s * (z.1 + z.2)) ∨ u = fun z => s * (z.1 - z.2))
    (moves : u (run (T + 104) (start S)).pos = u (run T (start S)).pos + 4)
    (old : ∀ z ∈ S, (∀ n, n < T + 312 → (run n (start S)).pos ≠ z) →
      u z + 9 < u (run (T + 312) (start S)).pos)
    (seen : ∀ n, n < T → u (run n (start S)).pos + 9 < u (run (T + 312) (start S)).pos) :
    Highway (start S) := sorry

end AntSurgery
