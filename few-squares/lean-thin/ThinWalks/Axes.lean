module

public import ThinWalks.Defs

/-!
# Lines, gaps and traffic

A line of one of the two diagonal axes lies between two neighbouring values. The black squares of a
start and the first square of the ant occupy finitely many values of each axis, and between two
neighbouring occupied values there is a gap, which can be long. The traffic of a start says how the
ant uses the lines of the gaps: all lines but a few are crossed only a few times, and these
crossings look alike. A thin walk has bounded traffic.
-/

public section

namespace ThinWalks

/-! ## The two axes -/

/-- The two diagonal axes of the plane. -/
inductive Axis where
  | sum
  | diff

/-- The value of a square: `x + y` on the first axis, `x - y` on the second one. -/
@[expose] def Axis.value : Axis → Square → Int
  | .sum, z => z.1 + z.2
  | .diff, z => z.1 - z.2

/-- The other axis. -/
@[expose] def Axis.other : Axis → Axis
  | .sum => .diff
  | .diff => .sum

/-! ## Crossings -/

/-- Step `n` crosses the line `w` of the axis `u`: from the values `≤ w - 1` to the values `≥ w`, or
back. (The steps are numbered from 0. Every step crosses exactly one line of each axis.) -/
@[expose] def Across (a : World) (u : Axis) (w : Int) (n : Nat) : Prop :=
  ¬(u.value (run n a).pos < w ↔ u.value (run (n + 1) a).pos < w)

instance (a : World) (u : Axis) (w : Int) (n : Nat) : Decidable (Across a u w n) :=
  inferInstanceAs (Decidable (¬ _))

/-- How often the line `w` is crossed in the first `t` steps. -/
@[expose] def times (a : World) (u : Axis) (w : Int) (t : Nat) : Nat :=
  ((List.range t).filter fun n => decide (Across a u w n)).length

/-- The mark of a crossing: its heading, and the value on the other axis of the square that is
left. -/
@[expose] def markOn (a : World) (u : Axis) (n : Nat) : Fin 4 × Int :=
  ((run (n + 1) a).dir, u.other.value (run n a).pos)

/-! ## Gaps -/

/-- The value `c` is occupied: by a black square of the start, or by the ant on `(0, 0)`. -/
@[expose] def Occupied (S : List Square) (u : Axis) (c : Int) : Prop :=
  c = 0 ∨ ∃ z ∈ S, u.value z = c

/-- `p < q` are neighbouring occupied values. Between them lies a gap. -/
structure Gap (S : List Square) (u : Axis) (p q : Int) : Prop where
  low : Occupied S u p
  high : Occupied S u q
  order : p < q
  free : ∀ c, p < c → c < q → ¬Occupied S u c

/-- The line `w` belongs to the gap between `p` and `q`: `w - 1` and `w` both lie in the gap. -/
@[expose] def LineIn (p q w : Int) : Prop := p < w - 1 ∧ w < q

/-! ## Traffic -/

/-- At most `k` things have the property `P`. -/
@[expose] def AtMost {α : Type} (k : Nat) (P : α → Prop) : Prop :=
  ∀ l : List α, l.Nodup → (∀ x ∈ l, P x) → l.length ≤ k

/-- The traffic of the start `S` up to step `t` is at most `(B, E, W)`. -/
structure Traffic (S : List Square) (B E W t : Nat) : Prop where
  /-- In every gap at most `E` lines have been crossed more than `B` times. -/
  heavy : ∀ u p q, Gap S u p q →
    AtMost E fun w => LineIn p q w ∧ B < times (start S) u w t
  /-- In every gap the crossings of the other lines have together at most `W` different marks. -/
  light : ∀ u p q, Gap S u p q →
    AtMost W fun m => ∃ w n, LineIn p q w ∧ times (start S) u w t ≤ B ∧
      n < t ∧ Across (start S) u w n ∧ markOn (start S) u n = m

/-! ## The size -/

/-- The extent of the start is at most `L`: the occupied values of the two axes lie in two
intervals whose lengths are together at most `L`. -/
@[expose] def Extent (S : List Square) (L : Nat) : Prop :=
  ∃ a a' b b' : Int, (∀ c, Occupied S .sum c → a ≤ c ∧ c ≤ a') ∧
    (∀ c, Occupied S .diff c → b ≤ c ∧ c ≤ b') ∧ (a' - a) + (b' - b) ≤ L

end ThinWalks
