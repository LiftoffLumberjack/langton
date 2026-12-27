/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Langton's ant: the main statements

The ant stands on a square of the plane grid and has a heading. On a white square it turns right,
on a black one it turns left. It flips the colour of the square and goes one square ahead.

This file spells out every definition that the main theorems of the library use, and states these
theorems. `Solution.lean` proves them.

* `exists_not_eventuallyPeriodic`: for every `n ≥ 9` some start with exactly `n` black squares never
  builds a highway, of any period. So the highway conjecture is false.
* `infinite_range_pos`: from no start, finite or not, does the ant stay in a bounded area.
* `step_bijective` and `step_periodicPts`: every step can be undone, and no state ever comes back.
* `readsBlack_empty_add`, `exists_pos_empty_add` and `empty_onset`: on the empty grid the known
  highway begins at step 9977, and no period of the turns, of any length, begins earlier.

What the theorems do **not** say: whether nine is the least number. We do not prove here that every
start with one to eight black squares ends on a highway.
-/

@[expose] public section

open Filter
open scoped symmDiff

namespace LangtonAnt

/-! ### The ant -/

/-- A square of the plane grid. -/
abbrev Square : Type := ℤ × ℤ

/-- The square one step ahead of `(0, 0)` in the direction of a heading: 0 is north, 1 east,
2 south and 3 west. -/
def unit : ZMod 4 → Square :=
  ![(0, 1), (1, 0), (0, -1), (-1, 0)]

/-- The ant on its grid: where it stands, where it looks, and which squares are black. The set of
black squares may be infinite. -/
@[ext]
structure State where
  /-- The square of the ant. -/
  pos : Square
  /-- The heading of the ant. -/
  heading : ZMod 4
  /-- The black squares. -/
  black : Set Square

/-- The heading after the turn: right on white, left on black. -/
noncomputable def State.turned (s : State) : ZMod 4 :=
  open scoped Classical in if s.pos ∈ s.black then s.heading - 1 else s.heading + 1

/-- One step: turn, flip the colour of the square on which the ant stands, go one square ahead. -/
noncomputable def step (s : State) : State where
  pos := s.pos + unit s.turned
  heading := s.turned
  black := s.black ∆ {s.pos}

/-- The ant on `(0, 0)`, facing north, with the black squares `B`. -/
def start (B : Set Square) : State := ⟨(0, 0), 0, B⟩

/-- The ant reads a black square in step `n`, counted from 0. It turns left in this step if this
holds, and right if not, so `ReadsBlack s` is the sequence of its turns. -/
def ReadsBlack (s : State) (n : ℕ) : Prop := (step^[n] s).pos ∈ (step^[n] s).black

/-- From some step on the turns repeat with a positive period. Before that anything may happen.
Only the turns are compared, not the squares: every highway has this property, whatever its
period. -/
def EventuallyPeriodic (s : State) : Prop :=
  ∃ p > 0, ∀ᶠ n in atTop, (ReadsBlack s (n + p) ↔ ReadsBlack s n)

/-! ### Starts that never build a highway -/

/-- For every `n ≥ 9` some set of exactly `n` black squares gives a walk whose turns never become
periodic. So the highway conjecture is false, and nine black squares are enough. -/
theorem exists_not_eventuallyPeriodic (n : ℕ) (hn : 9 ≤ n) :
    ∃ B : Finset Square, B.card = n ∧ ¬ EventuallyPeriodic (start B) := sorry

/-! ### Every start -/

/-- No finite box contains all squares that the ant visits, even with infinitely many black squares
at the start. It may still come back to a box again and again. -/
theorem infinite_range_pos (s : State) :
    (Set.range fun n => (step^[n] s).pos).Infinite := sorry

/-- The step can be undone: every state has exactly one past. -/
theorem step_bijective : Function.Bijective step := sorry

/-- No state ever comes back. -/
theorem step_periodicPts : Function.periodicPts step = ∅ := sorry

/-! ### The known highway -/

/-- On the empty grid the turns repeat after 104 steps from step 9977 on. -/
theorem readsBlack_empty_add (i : ℕ) :
    ReadsBlack (start ∅) (9977 + i + 104) ↔ ReadsBlack (start ∅) (9977 + i) := sorry

/-- On the empty grid the turns cannot become periodic before step 9977, whatever the period. -/
theorem empty_onset (T q : ℕ) (hq : 0 < q)
    (h : ∀ i, ReadsBlack (start ∅) (T + i + q) ↔ ReadsBlack (start ∅) (T + i)) :
    9977 ≤ T := sorry

/-- One fixed vector, two squares along each axis, moves the ant's square at every step from 9977 on
to its square 104 steps later. -/
theorem exists_pos_empty_add : ∃ v : Square, |v.1| = 2 ∧ |v.2| = 2 ∧ ∀ i,
    (step^[9977 + i + 104] (start ∅)).pos = (step^[9977 + i] (start ∅)).pos + v := sorry

end LangtonAnt
