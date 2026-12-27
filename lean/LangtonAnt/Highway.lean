/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Run

/-!
# Certifying an infinite highway by a finite walk

Compare the start of one period with its end on a set of squares closed under the shift.
It suffices to compare the initial colours of every possible future read, even when the ant
crosses its trail many times during a period. As the two ants go one step farther, they flip
corresponding squares. Agreement therefore persists throughout the comparison.

* `Highway.of_region` uses agreement on any forward-invariant set.
* `Run.checkHighway` checks the same hypotheses on finite boards. A reverse pass through the
  second list also detects a black square whose preimage under the shift is white.
* `Highway.of_check` gives the infinite conclusion for the original dynamics.

The starting state of a highway is the state at its onset. To allow for a preceding walk one
may apply the criterion to `s.walk T` and use `Run.state_walk` to identify its state.
-/

@[expose] public section

namespace LangtonAnt

/-- The same initial position and heading and the same sequence of turns determine every
later pose, even for two different colourings. -/
theorem pose_iterate_congr {s t : State} (hp : t.pos = s.pos) (hh : t.heading = s.heading)
    (h : ∀ i, ReadsBlack t i ↔ ReadsBlack s i) (n : ℕ) :
    (step^[n] t).pos = (step^[n] s).pos ∧ (step^[n] t).heading = (step^[n] s).heading := by
  induction n with
  | zero => exact ⟨hp, hh⟩
  | succ n ih =>
    have ht : (step^[n] t).turned = (step^[n] s).turned := by
      by_cases hr : ReadsBlack s n
      · rw [State.turned_of_mem ((h n).mpr hr), State.turned_of_mem hr, ih.2]
      · rw [State.turned_of_notMem (mt (h n).mp hr), State.turned_of_notMem hr, ih.2]
    simp only [Function.iterate_succ_apply', step_pos, step_heading, ht, ih.1, and_self]

/-- A translated walk with a positive period and a nonzero shift. The colours read, headings
and positions agree after each period, with that shift applied to the positions. -/
structure Highway (s : State) (p : ℕ) (v : Square) : Prop where
  /-- A period takes at least one step. -/
  period_pos : 0 < p
  /-- The ant makes genuine progress along the grid. -/
  shift_ne_zero : v ≠ 0
  /-- Corresponding positions are related by the translation. -/
  pos (i : ℕ) : (step^[i + p] s).pos = (step^[i] s).pos + v
  /-- The ant has the same heading at corresponding positions. -/
  heading (i : ℕ) : (step^[i + p] s).heading = (step^[i] s).heading
  /-- Corresponding reads give the same colour. -/
  readsBlack (i : ℕ) : ReadsBlack s (i + p) ↔ ReadsBlack s i

/-- After any number of steps the same period and shift still describe this highway. -/
theorem Highway.iterate {s : State} {p : ℕ} {v : Square}
    (h : Highway s p v) (n : ℕ) : Highway (step^[n] s) p v where
  period_pos := h.period_pos
  shift_ne_zero := h.shift_ne_zero
  pos i := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_right_comm]
    exact h.pos (i + n)
  heading i := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_right_comm]
    exact h.heading (i + n)
  readsBlack i := by
    rw [readsBlack_iterate, readsBlack_iterate, Nat.add_right_comm]
    exact h.readsBlack (i + n)

/-- From any phase, `n` whole periods add `n` copies of the shift. -/
theorem Highway.pos_add_mul {s : State} {p : ℕ} {v : Square}
    (h : Highway s p v) (i n : ℕ) :
    (step^[i + n * p] s).pos = (step^[i] s).pos + n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, ← Nat.add_assoc, h.pos, ih, succ_nsmul, add_assoc]

namespace Highway

variable {s : State} {p : ℕ} {v : Square} {H : Set Square}

/-- The two states agree on a region after shifting the second perspective by `v`. -/
private def Agree (s t : State) (v : Square) (H : Set Square) : Prop :=
  t.pos = s.pos + v ∧ t.heading = s.heading ∧
    ∀ q ∈ H, q + v ∈ t.black ↔ q ∈ s.black

private theorem read_agree {a b : State} (h : Agree a b v H) (ha : a.pos ∈ H) :
    b.pos ∈ b.black ↔ a.pos ∈ a.black := by
  rw [h.1]
  exact h.2.2 a.pos ha

private theorem step_agree {a b : State} (h : Agree a b v H) (ha : a.pos ∈ H) :
    Agree (step a) (step b) v H := by
  have hh : b.turned = a.turned := by
    by_cases hmem : a.pos ∈ a.black
    · rw [a.turned_of_mem hmem, b.turned_of_mem ((read_agree h ha).mpr hmem), h.2.1]
    · rw [a.turned_of_notMem hmem, b.turned_of_notMem (mt (read_agree h ha).mp hmem),
        h.2.1]
  refine ⟨?_, hh, ?_⟩
  · rw [step_pos, step_pos, h.1, hh, add_right_comm]
  · intro z hz
    by_cases ez : z = a.pos
    · subst z
      rw [← h.1, pos_mem_step_black, pos_mem_step_black]
      exact not_congr (read_agree h ha)
    · have hne : z + v ≠ b.pos := by simpa [h.1] using ez
      rw [mem_step_black_of_ne hne, mem_step_black_of_ne ez]
      exact h.2.2 z hz

/-- If one period uses a region closed under the shift, the translated pose and agreement
of the black sets throughout that region suffice to certify all subsequent periods. -/
theorem of_region (hperiod : 0 < p) (hshift : v ≠ 0)
    (hH : ∀ z ∈ H, z + v ∈ H) (hp : (step^[p] s).pos = s.pos + v)
    (hh : (step^[p] s).heading = s.heading)
    (hcell : ∀ z ∈ H, z + v ∈ (step^[p] s).black ↔ z ∈ s.black)
    (hvisit : ∀ i < p, (step^[i] s).pos ∈ H) : Highway s p v := by
  have all (i : ℕ) :
      Agree (step^[i] s) (step^[i + p] s) v H ∧ (step^[i] s).pos ∈ H := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hm : Agree (step^[i] s) (step^[i + p] s) v H := by
        cases i with
        | zero =>
          rw [Nat.zero_add]
          exact ⟨hp, hh, hcell⟩
        | succ j =>
          rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact step_agree (ih j (Nat.lt_succ_self _)).1 (ih j (Nat.lt_succ_self _)).2
      refine ⟨hm, ?_⟩
      rcases lt_or_ge i p with hlt | hge
      · exact hvisit i hlt
      · have hj := ih (i - p) (by omega)
        rw [← Nat.sub_add_cancel hge, hj.1.1]
        exact hH _ hj.2
  exact ⟨hperiod, hshift, fun i => (all i).1.1, fun i => (all i).1.2.1,
    fun i => read_agree (all i).1 (all i).2⟩

end Highway

/-- Check the end pose, all visits in the proposed period and the black sets on `D`.
Both directions matter because the last step can leave a new black site in the region. -/
def Run.checkHighway (r : Run) (p : ℕ) (v : Square) (D : Square → Bool) : Bool :=
  let t := r.walk p
  decide (0 < p ∧ v ≠ 0 ∧ t.pos = r.pos + v ∧ t.heading = r.heading) &&
  ((List.range p).all fun i => D (r.walk i).pos) &&
  (r.black.toList.all fun q => !D q || t.black.mem (q + v)) &&
  (t.black.toList.all fun q => !D (q - v) || r.black.mem (q - v))

/-- A successful finite check proves the infinite highway when the shift preserves the region. -/
theorem Highway.of_check {r : Run} {p : ℕ} {v : Square} {D : Square → Bool}
    (hD : ∀ q, D q = true → D (q + v) = true)
    (check : r.checkHighway p v D = true) : Highway r.state p v := by
  simp only [Run.checkHighway, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Board.mem_toList, Bool.or_eq_true, Bool.not_eq_true'] at check
  obtain ⟨⟨⟨⟨hp, hv, hpos, hh⟩, hread⟩, hf⟩, hb⟩ := check
  apply Highway.of_region (H := {q | D q}) hp hv hD
  · rw [← Run.state_walk]
    exact hpos
  · rw [← Run.state_walk]
    exact hh
  · rw [← Run.state_walk]
    intro q hq
    change D q = true at hq
    constructor
    · intro h
      have back := hb (q + v) h
      rw [add_sub_cancel_right] at back
      exact back.resolve_left (by simp [hq])
    · intro h
      exact (hf q h).resolve_left (by simp [hq])
  · intro i hi
    rw [← Run.state_walk]
    exact hread i hi

end LangtonAnt
