/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Basic

/-!
# Checkerboard parity

Each move crosses from one colour of a checkerboard to the other, regardless of the
paint left by the ant. At the same time the heading switches between the horizontal
and vertical axes. Thus the incoming axis of any given square is fixed once the
initial state is fixed.
-/

@[expose] public section

namespace LangtonAnt

private theorem turned_parity (s : State) :
    (s.turned.val : ZMod 2) = (s.heading.val : ZMod 2) + 1 := by
  have turns : ∀ d : ZMod 4,
      ((d - 1).val : ZMod 2) = (d.val : ZMod 2) + 1 ∧
      ((d + 1).val : ZMod 2) = (d.val : ZMod 2) + 1 := by decide
  by_cases h : s.pos ∈ s.black
  · rw [State.turned_of_mem h]
    exact (turns s.heading).1
  · rw [State.turned_of_notMem h]
    exact (turns s.heading).2

/-- After `n` steps the heading has switched axes `n` times. Even headings are vertical. -/
theorem heading_parity (s : State) (n : ℕ) :
    ((step^[n] s).heading.val : ZMod 2) = (s.heading.val : ZMod 2) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_heading, turned_parity, ih, add_assoc, Nat.cast_succ]

private theorem unit_parity : ∀ d : ZMod 4, ((unit d).1 + (unit d).2 : ZMod 2) = 1 := by
  decide

/-- The ant changes checkerboard parity at every step. -/
theorem pos_parity (s : State) (n : ℕ) :
    ((step^[n] s).pos.1 + (step^[n] s).pos.2 : ZMod 2) =
      (s.pos.1 + s.pos.2 : ZMod 2) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step_pos]
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    rw [add_add_add_comm, unit_parity, ih, add_assoc, Nat.cast_succ]

/-- At equal positions the headings have the same axis.
At time zero this refers to the assigned heading. -/
theorem heading_parity_eq_of_pos_eq {s : State} {m n : ℕ}
    (h : (step^[m] s).pos = (step^[n] s).pos) :
    ((step^[m] s).heading.val : ZMod 2) = ((step^[n] s).heading.val : ZMod 2) := by
  have hp := pos_parity s m
  rw [h, pos_parity] at hp
  rw [heading_parity, heading_parity, add_left_cancel hp.symm]

end LangtonAnt
