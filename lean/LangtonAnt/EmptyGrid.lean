/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Highway
import LangtonAnt.Period
import LangtonAnt.Symmetry
import Mathlib.Tactic.Abel

/-!
# The highway on the empty grid

The black and white reads repeat every 104 turns from step 9977. Over one period the walk moves
two squares west and two south. The certificate compares colours in a region closed under
this shift. The black squares left behind outside this region have no effect on future reads.

Hao Ke proved in Lean on 24 August 2026 that the empty-grid highway continues from step 9977.
Oliver Boersma gave a finite certificate on 10 December 2026 and explained why the first repeating
turn comes one move after the first repeating direction.

Here we exclude every earlier onset by comparing the reads at 9976 and 10080. They disagree,
whereas shifting both times by a putative positive period would put them in the repeating tail.
Time is counted before turning.
-/

@[expose] public section

open Filter

namespace LangtonAnt

private def entry : Run := (Run.start []).walk 9977
private def drift : Square := (-2, -2)

/-- A diagonal region extending indefinitely to the south-west. -/
private def corridor (q : Square) : Bool :=
  decide (18 ≤ q.2 - q.1 ∧ q.2 - q.1 ≤ 28 ∧ q.2 ≤ 10 ∧
    (q.1 ≤ -15 ∨ (q.1 = -14 ∧ 7 ≤ q.2 ∧ q.2 ≤ 8)))

private theorem closedUnderShift (q : Square) (ha : corridor q = true) :
    corridor (q + drift) = true := by
  rw [corridor, decide_eq_true_eq] at ha ⊢
  have he : (q + drift).2 - (q + drift).1 = q.2 - q.1 := by
    change q.2 + (-2) - (q.1 + (-2)) = q.2 - q.1
    omega
  rw [he]
  refine ⟨ha.1, ha.2.1, ?_, Or.inl ?_⟩
  · change q.2 + (-2) ≤ 10
    omega
  · change q.1 + (-2) ≤ -15
    omega

set_option maxRecDepth 1000000 in
private theorem verified :
    entry.checkHighway 104 drift corridor = true ∧
    ((Run.start []).walk 9976).read = true ∧ ((Run.start []).walk 10080).read = false := by
  decide +kernel

private theorem start_empty : (Run.start []).state = start ∅ := by
  simp [Run.state, Run.start, start]

private theorem entry_state : entry.state = step^[9977] (start ∅) := by
  rw [entry, Run.state_walk, start_empty]

/-- On the empty grid the ordinary highway at step 9977 has period 104 and shift `(-2, -2)`.
The kernel checks the finite walk and both exceptional reads in about seven seconds. -/
theorem highway_empty : Highway (step^[9977] (start ∅)) 104 (-2, -2) := by
  rw [← entry_state]
  exact Highway.of_check closedUnderShift verified.1

/-- On the empty grid the turns repeat every 104 steps from step 9977 on. -/
theorem readsBlack_empty_add (i : ℕ) :
    ReadsBlack (start ∅) (9977 + i + 104) ↔ ReadsBlack (start ∅) (9977 + i) := by
  have hh := highway_empty.readsBlack i
  rw [readsBlack_iterate, readsBlack_iterate, Nat.add_comm (i + 104) 9977,
    Nat.add_comm i 9977, ← Nat.add_assoc] at hh
  exact hh

private theorem last_difference :
    ReadsBlack (start ∅) 9976 ∧ ¬ReadsBlack (start ∅) 10080 := by
  rw [← start_empty, ← Run.read_walk, ← Run.read_walk]
  exact ⟨verified.2.1, by simp [verified.2.2]⟩

/-- On the empty grid the turns cannot become periodic before step 9977, whatever the period. -/
theorem empty_onset (T q : ℕ) (hq : 0 < q)
    (h : ∀ i, ReadsBlack (start ∅) (T + i + q) ↔ ReadsBlack (start ∅) (T + i)) :
    9977 ≤ T := by
  suffices hh : ∀ turn : ℕ → Prop, turn 9976 ∧ ¬turn 10080 →
      (∀ i, turn (9977 + i + 104) ↔ turn (9977 + i)) →
      (∀ i, turn (T + i + q) ↔ turn (T + i)) → 9977 ≤ T from
    hh (ReadsBlack (start ∅)) last_difference readsBlack_empty_add h
  intro turn hd hw hp
  by_contra! hlt
  have ha := hp (9976 - T)
  have hb := hp (10080 - T)
  rw [Nat.add_sub_of_le (by omega : T ≤ 9976)] at ha
  rw [Nat.add_sub_of_le (by omega : T ≤ 10080)] at hb
  have ht := hw (q - 1)
  rw [show 9977 + (q - 1) + 104 = 10080 + q by omega,
    show 9977 + (q - 1) = 9976 + q by omega] at ht
  exact hd.2 (hb.mp (ht.mpr (ha.mpr hd.1)))

/-- The same shift by two squares along each axis relates positions 104 steps apart after
the onset of the highway on the empty grid. -/
theorem exists_pos_empty_add : ∃ v : Square, |v.1| = 2 ∧ |v.2| = 2 ∧ ∀ i,
    (step^[9977 + i + 104] (start ∅)).pos = (step^[9977 + i] (start ∅)).pos + v := by
  refine ⟨(-2, -2), by decide, by decide, fun i => ?_⟩
  have hh := highway_empty.pos i
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.add_comm (i + 104) 9977, Nat.add_comm i 9977, ← Nat.add_assoc] at hh
  exact hh

/-- A walk that reaches the known highway has eventually periodic reads. -/
theorem EndsOnHighway.eventuallyPeriodic {s : State} (h : EndsOnHighway s) :
    EventuallyPeriodic s := by
  obtain ⟨T, hT⟩ := h
  refine ⟨104, by decide, eventually_atTop.2 ⟨T, ?_⟩⟩
  intro n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_assoc, hT, hT, ← Nat.add_assoc, readsBlack_empty_add]

private theorem displacement_eq {t e : State} (hh : t.heading = e.heading)
    (h : ∀ i, ReadsBlack t i ↔ ReadsBlack e i) (n : ℕ) :
    (step^[n] t).pos - t.pos = (step^[n] e).pos - e.pos := by
  have hc := (pose_iterate_congr (s := e.translate (t.pos - e.pos)) (t := t)
    (by change t.pos = e.pos + (t.pos - e.pos); abel) hh
    (fun i => by rw [h, readsBlack_translate]) n).1
  rw [hc, iterate_step_translate]
  change (step^[n] e).pos + (t.pos - e.pos) - t.pos = _
  abel

/-- If the turns agree with the ordinary highway from the empty grid, then from some time
on the walk is a highway of period 104, moving two squares along each axis per period. -/
theorem EndsOnHighway.exists_highway {s : State} (h : EndsOnHighway s) :
    ∃ n v, |v.1| = 2 ∧ |v.2| = 2 ∧ Highway (step^[n] s) 104 v := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨e, he⟩ : ∃ e, e = step^[9977] (start ∅) := ⟨_, rfl⟩
  have hh : Highway e 104 (-2, -2) := by rw [he]; exact highway_empty
  have hr : ∀ i, ReadsBlack (step^[T] s) i ↔ ReadsBlack e i := by
    intro i
    rw [he, readsBlack_iterate, readsBlack_iterate, Nat.add_comm i T, Nat.add_comm i 9977]
    exact hT i
  have hE : (step^[104] e).pos = e.pos + (-2, -2) := by
    have h0 := hh.pos 0
    rw [Nat.zero_add, Function.iterate_zero_apply] at h0
    exact h0
  obtain ⟨v, hv⟩ := Highway.of_readsBlack (s := step^[T] s) (p := 104) (by decide) (fun i => by
    rw [hr, hr]; exact hh.readsBlack i)
  have hv' : v = (step^[104] (step^[T] s)).pos - (step^[T] s).pos := by
    have := hv.pos 0
    simp only [Nat.zero_add, Function.iterate_zero_apply] at this
    rw [this]; abel
  refine ⟨T, v, ?_⟩
  suffices hw : |v.1| = 2 ∧ |v.2| = 2 from ⟨hw.1, hw.2, hv⟩
  have four : ∀ a b : ZMod 4,
      a = b ∨ a = b + 1 ∨ a = b + 1 + 1 ∨ a = b + 1 + 1 + 1 := by decide
  rcases four (step^[T] s).heading e.heading with hh | hh | hh | hh
  · rw [hv', displacement_eq hh hr, hE]
    generalize e.pos = a
    simp
  · rw [hv', displacement_eq (e := e.rotate) hh (fun i => by rw [hr, readsBlack_rotate]),
      iterate_step_rotate]
    generalize step^[104] e = f at hE ⊢
    simp [State.rotate, hE]
  · rw [hv', displacement_eq (e := e.rotate.rotate) hh
      (fun i => by rw [hr, readsBlack_rotate, readsBlack_rotate]),
      iterate_step_rotate, iterate_step_rotate]
    generalize step^[104] e = f at hE ⊢
    simp [State.rotate, hE]
  · rw [hv', displacement_eq (e := e.rotate.rotate.rotate) hh
      (fun i => by rw [hr, readsBlack_rotate, readsBlack_rotate, readsBlack_rotate]),
      iterate_step_rotate, iterate_step_rotate, iterate_step_rotate]
    generalize step^[104] e = f at hE ⊢
    simp [State.rotate, hE]

end LangtonAnt
