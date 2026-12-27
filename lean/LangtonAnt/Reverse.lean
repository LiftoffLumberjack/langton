/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Basic
import Mathlib.Tactic.Abel

/-!
# Reversing the ant

An ant running backwards also obeys the ordinary turn rule. Put it at the square behind
the current pose and face it backwards. Its first read sees the colour just after the last
flip, so the turn has the opposite sense. Reversing the pose on each end of a forward step
therefore gives the inverse of `LangtonAnt.step`.

The construction works for any colouring. In particular it leaves the black set alone
when changing the direction of travel. For the inverse step as part of the unboundedness
argument see D. Gale, *The Industrious Ant*, Math. Intelligencer **15** (1993), no. 2,
p. 55. Here it is bundled as a permutation on all colourings.
-/

@[expose] public section

namespace LangtonAnt

/-- The state for running the ant back along its track, looking down the last edge. -/
def State.reverse (s : State) : State :=
  ⟨s.pos - unit s.heading, s.heading + 2, s.black⟩

private theorem unit_add_two : ∀ d : ZMod 4, unit (d + 2) = -unit d := by decide

/-- Reversing the direction of travel twice restores the whole state. -/
@[simp] theorem State.reverse_reverse (s : State) : s.reverse.reverse = s := by
  apply State.ext
  · change s.pos - unit s.heading - unit (s.heading + 2) = s.pos
    rw [unit_add_two, sub_neg_eq_add, sub_add_cancel]
  · change s.heading + 2 + 2 = s.heading
    rw [add_assoc, show (2 + 2 : ZMod 4) = 0 by decide, add_zero]
  · rfl

private theorem reverse_step_pos (s : State) : (step s).reverse.pos = s.pos := by
  exact add_sub_cancel_right _ _

private theorem turned_reverse_step (s : State) :
    (step s).reverse.turned = s.heading + 2 := by
  have hc : (step s).reverse.pos ∈ (step s).reverse.black ↔ s.pos ∉ s.black := by
    rw [reverse_step_pos]
    change s.pos ∈ (step s).black ↔ _
    exact pos_mem_step_black
  by_cases h : s.pos ∈ s.black
  · rw [State.turned_of_notMem (mt hc.mp (not_not.mpr h))]
    change s.turned + 2 + 1 = s.heading + 2
    rw [State.turned_of_mem h]
    abel
  · rw [State.turned_of_mem (hc.mpr h)]
    change s.turned + 2 - 1 = s.heading + 2
    rw [State.turned_of_notMem h]
    abel

/-- Taking one step in the reversed picture undoes one forward step. -/
@[simp] theorem step_reverse_step (s : State) : step (step s).reverse = s.reverse := by
  apply State.ext
  · rw [step_pos, reverse_step_pos, turned_reverse_step, unit_add_two]
    exact (sub_eq_add_neg _ _).symm
  · exact turned_reverse_step s
  · ext z
    rw [mem_step_black, reverse_step_pos]
    change (z ∈ (step s).black ∧ z ≠ s.pos ∨ z = s.pos ∧ s.pos ∉ (step s).black) ↔
      z ∈ s.black
    rw [pos_mem_step_black, not_not]
    rcases eq_or_ne z s.pos with rfl | hz
    · simp
    · rw [mem_step_black_of_ne hz]
      simp [hz]

/-- The permutation of all ant states obtained by taking a single step.
Its inverse is a forward step between two reversals of the pose. -/
noncomputable def stepEquiv : State ≃ State where
  toFun := step
  invFun s := (step s.reverse).reverse
  left_inv s := by simp
  right_inv s := by simp

/-- The forward map of the ant permutation. -/
@[simp] theorem stepEquiv_apply (s : State) : stepEquiv s = step s := rfl

/-- The unique predecessor of a state, expressed using an ordinary ant step. -/
theorem stepEquiv_symm_apply (s : State) :
    stepEquiv.symm s = (step s.reverse).reverse := rfl

/-- Every ant state has a unique predecessor. -/
theorem step_bijective : Function.Bijective step := stepEquiv.bijective

end LangtonAnt
