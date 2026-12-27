/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Basic
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Abel

/-!
# Symmetries of Langton's ant

Translations and clockwise quarter turns preserve every read. A reflection exchanges
left with right, so it must also exchange the colours. This last operation takes
a finite black set to a cofinite one and is a reason to allow arbitrary colourings.
In all three cases the identities for whole runs follow from a commutation law for
a single step.
-/

@[expose] public section

namespace LangtonAnt

/-- Move the ant and every black square by the displacement `v`. -/
def State.translate (v : Square) (s : State) : State :=
  ⟨s.pos + v, s.heading, (· + v) '' s.black⟩

/-- Rotate the entire state clockwise through a right angle about the origin. -/
def State.rotate (s : State) : State :=
  ⟨(s.pos.2, -s.pos.1), s.heading + 1, (fun p : Square => (p.2, -p.1)) '' s.black⟩

/-- Reflect across the vertical axis and exchange black and white everywhere.
For finite black support this produces cofinite black support. -/
def State.reflect (s : State) : State :=
  ⟨(-s.pos.1, s.pos.2), -s.heading, ((fun p : Square => (-p.1, p.2)) '' s.black)ᶜ⟩

private theorem black_translate (v : Square) (s : State) (p : Square) :
    p + v ∈ (s.translate v).black ↔ p ∈ s.black := by
  change p + v ∈ (· + v) '' s.black ↔ _
  simp

private theorem turned_translate (v : Square) (s : State) :
    (s.translate v).turned = s.turned := by
  by_cases h : s.pos ∈ s.black
  · rw [State.turned_of_mem ((black_translate v s s.pos).mpr h), State.turned_of_mem h]
    rfl
  · rw [State.turned_of_notMem (mt (black_translate v s s.pos).mp h), State.turned_of_notMem h]
    rfl

/-- Moving the whole picture by a fixed vector commutes with the ant's step. -/
theorem step_translate (v : Square) (s : State) :
    step (s.translate v) = (step s).translate v := by
  apply State.ext
  · rw [step_pos, turned_translate]
    exact add_right_comm _ _ _
  · exact turned_translate v s
  · ext z
    obtain ⟨p, rfl⟩ : ∃ p : Square, p + v = z := ⟨z - v, sub_add_cancel z v⟩
    have hb : (s.translate v).pos ∈ (s.translate v).black ↔ s.pos ∈ s.black :=
      black_translate v s s.pos
    rw [mem_step_black, black_translate, black_translate, hb, mem_step_black]
    change (_ ∧ p + v ≠ s.pos + v ∨ p + v = s.pos + v ∧ _) ↔ _
    simp

private theorem black_rotate (s : State) (p : Square) :
    (p.2, -p.1) ∈ s.rotate.black ↔ p ∈ s.black := by
  change (p.2, -p.1) ∈ (fun q : Square => (q.2, -q.1)) '' s.black ↔ _
  simp [Set.mem_image, Prod.ext_iff, and_comm]

private theorem turned_rotate (s : State) : s.rotate.turned = s.turned + 1 := by
  by_cases h : s.pos ∈ s.black
  · rw [State.turned_of_mem ((black_rotate s s.pos).mpr h), State.turned_of_mem h]
    change s.heading + 1 - 1 = _
    abel
  · rw [State.turned_of_notMem (mt (black_rotate s s.pos).mp h), State.turned_of_notMem h]
    rfl

private theorem unit_rotate : ∀ d : ZMod 4, unit (d + 1) = ((unit d).2, -(unit d).1) := by
  decide

/-- One step commutes with a clockwise quarter turn of the entire picture. -/
theorem step_rotate (s : State) : step s.rotate = (step s).rotate := by
  apply State.ext
  · rw [step_pos, turned_rotate, unit_rotate]
    change (s.pos.2 + _, -s.pos.1 + _) =
      ((s.pos + unit s.turned).2, -(s.pos + unit s.turned).1)
    simp [add_comm]
  · exact turned_rotate s
  · ext z
    obtain ⟨p, rfl⟩ : ∃ p : Square, (p.2, -p.1) = z :=
      ⟨(-z.2, z.1), by simp⟩
    have hb : s.rotate.pos ∈ s.rotate.black ↔ s.pos ∈ s.black :=
      black_rotate s s.pos
    rw [mem_step_black, black_rotate, black_rotate, hb, mem_step_black]
    have eq : (p.2, -p.1) = s.rotate.pos ↔ p = s.pos := by
      simp [State.rotate, Prod.ext_iff, and_comm]
    simp only [eq, ne_eq]

private theorem black_reflect (s : State) (p : Square) :
    (-p.1, p.2) ∈ s.reflect.black ↔ p ∉ s.black := by
  change (-p.1, p.2) ∉ (fun q : Square => (-q.1, q.2)) '' s.black ↔ _
  apply not_congr
  simp [Set.mem_image, Prod.ext_iff]

private theorem turned_reflect (s : State) : s.reflect.turned = -s.turned := by
  by_cases h : s.pos ∈ s.black
  · rw [State.turned_of_notMem (mt (black_reflect s s.pos).mp (not_not.mpr h)),
      State.turned_of_mem h]
    change -s.heading + 1 = _
    abel
  · rw [State.turned_of_mem ((black_reflect s s.pos).mpr h), State.turned_of_notMem h]
    change -s.heading - 1 = _
    abel

private theorem unit_reflect : ∀ d : ZMod 4, unit (-d) = (-(unit d).1, (unit d).2) := by
  decide

/-- One step commutes with reflection in the vertical axis followed by colour exchange. -/
theorem step_reflect (s : State) : step s.reflect = (step s).reflect := by
  apply State.ext
  · rw [step_pos, turned_reflect, unit_reflect]
    change (-s.pos.1 + _, s.pos.2 + _) =
      (-(s.pos + unit s.turned).1, (s.pos + unit s.turned).2)
    simp [add_comm]
  · exact turned_reflect s
  · ext z
    obtain ⟨p, rfl⟩ : ∃ p : Square, (-p.1, p.2) = z :=
      ⟨(-z.1, z.2), by simp⟩
    have hb : s.reflect.pos ∈ s.reflect.black ↔ s.pos ∉ s.black :=
      black_reflect s s.pos
    rw [mem_step_black, black_reflect, black_reflect, hb, mem_step_black]
    have eq : (-p.1, p.2) = s.reflect.pos ↔ p = s.pos := by
      simp [State.reflect, Prod.ext_iff]
    simp only [eq, ne_eq, not_not]
    by_cases h : p = s.pos <;> simp [h]

/-- Moving the grid and the ant by the same vector commutes with any number of steps. -/
theorem iterate_step_translate (v : Square) (s : State) (n : ℕ) :
    step^[n] (s.translate v) = (step^[n] s).translate v :=
  (show Function.Commute step (State.translate v) from step_translate v).iterate_left n s

/-- A clockwise quarter turn commutes with any number of steps. -/
theorem iterate_step_rotate (s : State) (n : ℕ) :
    step^[n] s.rotate = (step^[n] s).rotate :=
  (show Function.Commute step State.rotate from step_rotate).iterate_left n s

/-- Reflection with colour exchange commutes with any number of steps. -/
theorem iterate_step_reflect (s : State) (n : ℕ) :
    step^[n] s.reflect = (step^[n] s).reflect :=
  (show Function.Commute step State.reflect from step_reflect).iterate_left n s

/-- A translation gives the same read at every time. -/
@[simp] theorem readsBlack_translate (v : Square) (s : State) (n : ℕ) :
    ReadsBlack (s.translate v) n ↔ ReadsBlack s n := by
  rw [ReadsBlack, ReadsBlack, iterate_step_translate v s n]
  exact black_translate _ _ _

/-- Clockwise rotation preserves all reads. -/
@[simp] theorem readsBlack_rotate (s : State) (n : ℕ) :
    ReadsBlack s.rotate n ↔ ReadsBlack s n := by
  rw [ReadsBlack, ReadsBlack, iterate_step_rotate s n]
  exact black_rotate _ _

/-- Reflection with colour exchange swaps the two letters in the turn sequence. -/
@[simp] theorem readsBlack_reflect (s : State) (n : ℕ) :
    ReadsBlack s.reflect n ↔ ¬ ReadsBlack s n := by
  rw [ReadsBlack, ReadsBlack, iterate_step_reflect s n]
  exact black_reflect _ _

/-- Translation preserves eventual periodicity of the turns. -/
@[simp] theorem eventuallyPeriodic_translate (v : Square) (s : State) :
    EventuallyPeriodic (s.translate v) ↔ EventuallyPeriodic s := by
  simp only [EventuallyPeriodic, readsBlack_translate]

/-- Rotation preserves eventual periodicity of the turns. -/
@[simp] theorem eventuallyPeriodic_rotate (s : State) :
    EventuallyPeriodic s.rotate ↔ EventuallyPeriodic s := by
  simp only [EventuallyPeriodic, readsBlack_rotate]

/-- Reflecting the grid and swapping colours preserves eventual periodicity. -/
@[simp] theorem eventuallyPeriodic_reflect (s : State) :
    EventuallyPeriodic s.reflect ↔ EventuallyPeriodic s := by
  simp only [EventuallyPeriodic, readsBlack_reflect, not_iff_not]

/-- Translating the walk preserves the empty-grid highway word. -/
@[simp] theorem endsOnHighway_translate (v : Square) (s : State) :
    EndsOnHighway (s.translate v) ↔ EndsOnHighway s := by
  simp only [EndsOnHighway, readsBlack_translate]

/-- Rotating the walk preserves the empty-grid highway word. -/
@[simp] theorem endsOnHighway_rotate (s : State) :
    EndsOnHighway s.rotate ↔ EndsOnHighway s := by
  simp only [EndsOnHighway, readsBlack_rotate]

end LangtonAnt
