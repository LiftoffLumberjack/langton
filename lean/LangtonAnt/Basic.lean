/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Langton's ant

The ant stands on a square of the plane grid and has a heading. On a white square it turns right,
on a black one it turns left. It flips the colour of the square and goes one square ahead.

## Main definitions

* `LangtonAnt.State`: the place and the heading of the ant, and the set of black squares.
* `LangtonAnt.step`: one step. The walk is `step^[n]`, so every lemma on `Nat.iterate` applies.
* `LangtonAnt.start B`: the ant on `(0, 0)`, facing north, with the black squares `B`.
* `LangtonAnt.ReadsBlack s n`: the ant reads a black square in step `n`. These are its turns.
* `LangtonAnt.EventuallyPeriodic s`: from some step on the turns repeat.
* `LangtonAnt.EndsOnHighway s`: from some step on the ant turns as it does on the empty grid from
  step 9977 on.

## Conventions

A square is a pair of integers, `(1, 0)` lies east and `(0, 1)` north of `(0, 0)`. The headings
0, 1, 2, 3 in `ZMod 4` are north, east, south and west, so a right turn adds 1. Steps are counted
from 0.

## References

* C. G. Langton, *Studying artificial life with cellular automata*, Physica D **22** (1986),
  120–149.
* L. A. Bunimovich and S. E. Troubetzkoy, *Recurrence properties of Lorentz lattice gas cellular
  automata*, J. Statist. Phys. **67** (1992), 289–302.
-/

@[expose] public section

open Filter
open scoped symmDiff

namespace LangtonAnt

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

/-- The ant ends on the known highway: from some step `T` on it turns as on the empty grid from
step 9977 on. The highway may point in any of the four diagonal directions. See
`EndsOnHighway.exists_highway` in `LangtonAnt.EmptyGrid` for the period and displacement.
The definition places no restrictions on black squares left behind. -/
def EndsOnHighway (s : State) : Prop :=
  ∃ T, ∀ i, ReadsBlack s (T + i) ↔ ReadsBlack (start ∅) (9977 + i)

/-! ### One step -/

/-- On a black square the ant turns left. -/
theorem State.turned_of_mem {s : State} (h : s.pos ∈ s.black) : s.turned = s.heading - 1 :=
  ite_eq_left h

/-- On a white square the ant turns right. -/
theorem State.turned_of_notMem {s : State} (h : s.pos ∉ s.black) : s.turned = s.heading + 1 :=
  ite_eq_right h

/-- After a step the ant looks in the direction into which it has turned. -/
@[simp] theorem step_heading (s : State) : (step s).heading = s.turned := rfl

/-- After a step the ant stands one square ahead, in the direction into which it has turned. -/
@[simp] theorem step_pos (s : State) : (step s).pos = s.pos + unit s.turned := rfl

/-- A step flips the colour of the square that the ant leaves. -/
@[simp] theorem step_black (s : State) : (step s).black = s.black ∆ {s.pos} := rfl

/-- The square that the ant leaves has changed its colour. -/
theorem pos_mem_step_black {s : State} : s.pos ∈ (step s).black ↔ s.pos ∉ s.black := by
  simp [Set.mem_symmDiff]

/-- All squares except the one that the ant leaves keep their colour. -/
theorem mem_step_black_of_ne {s : State} {z : Square} (h : z ≠ s.pos) :
    z ∈ (step s).black ↔ z ∈ s.black := by
  simp [Set.mem_symmDiff, h]

/-- The black squares after a step, in one formula. If it is known whether `z` is the square of the
ant, use `pos_mem_step_black` or `mem_step_black_of_ne`. -/
theorem mem_step_black {s : State} {z : Square} :
    z ∈ (step s).black ↔ (z ∈ s.black ∧ z ≠ s.pos ∨ z = s.pos ∧ s.pos ∉ s.black) := by
  rcases eq_or_ne z s.pos with rfl | h
  · rw [pos_mem_step_black]; simp
  · rw [mem_step_black_of_ne h]; simp [h]

/-- Reading a black square removes exactly one black square from a finite board. -/
theorem ncard_step_black_of_mem {s : State} (hs : s.black.Finite) (h : s.pos ∈ s.black) :
    (step s).black.ncard + 1 = s.black.ncard := by
  have he : (step s).black = s.black \ {s.pos} := by
    ext z
    rcases eq_or_ne z s.pos with rfl | hz
    · rw [pos_mem_step_black]
      simp [h]
    · rw [mem_step_black_of_ne hz]
      simp [hz]
  rw [he, Set.ncard_sdiff_singleton_add_one h hs]

/-- Reading a white square adds exactly one black square to a finite board. -/
theorem ncard_step_black_of_notMem {s : State} (hs : s.black.Finite) (h : s.pos ∉ s.black) :
    (step s).black.ncard = s.black.ncard + 1 := by
  have he : (step s).black = insert s.pos s.black := by
    ext z
    rw [mem_step_black, Set.mem_insert_iff]
    rcases eq_or_ne z s.pos with rfl | hz
    · simp [h]
    · simp [hz]
  rw [he, Set.ncard_insert_of_notMem h hs]

/-- At the start the ant is on `(0, 0)`. -/
@[simp] theorem start_pos (B : Set Square) : (start B).pos = (0, 0) := rfl

/-- At the start the ant faces north. -/
@[simp] theorem start_heading (B : Set Square) : (start B).heading = 0 := rfl

/-- The black squares of a start are the given ones. -/
@[simp] theorem start_black (B : Set Square) : (start B).black = B := rfl

/-! ### The walk -/

/-- In step 0 the ant reads the square on which it stands. -/
theorem readsBlack_zero {s : State} : ReadsBlack s 0 ↔ s.pos ∈ s.black := Iff.rfl

/-- The turns after the first step are the turns of the next state. -/
theorem readsBlack_succ {s : State} {n : ℕ} : ReadsBlack s (n + 1) ↔ ReadsBlack (step s) n := by
  rw [ReadsBlack, ReadsBlack, Function.iterate_succ_apply]

/-- The turns from step `m` on are the turns of the state after `m` steps. -/
theorem readsBlack_iterate {s : State} {m n : ℕ} :
    ReadsBlack (step^[m] s) n ↔ ReadsBlack s (n + m) := by
  rw [ReadsBlack, ReadsBlack, Function.iterate_add_apply]

/-- Whether the turns repeat from some step on does not depend on the first steps. -/
theorem eventuallyPeriodic_iterate {s : State} (m : ℕ) :
    EventuallyPeriodic (step^[m] s) ↔ EventuallyPeriodic s := by
  simp only [EventuallyPeriodic, readsBlack_iterate, eventually_atTop]
  refine exists_congr fun p => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨N, hN⟩
    refine ⟨N + m, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hn)
    have := hN k (by lia)
    rwa [add_right_comm] at this
  · rintro ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [add_right_comm]
    exact hN (n + m) (by lia)

/-- With finitely many black squares at the start there are finitely many after every number of
steps. -/
theorem finite_black_iterate {s : State} (h : s.black.Finite) (n : ℕ) :
    (step^[n] s).black.Finite := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_black]
    exact ih.symmDiff (Set.finite_singleton _)

end LangtonAnt
