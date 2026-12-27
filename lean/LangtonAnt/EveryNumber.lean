/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Reverse
public import LangtonAnt.Highway
public import LangtonAnt.Nine
public import LangtonAnt.Ten
public import LangtonAnt.Eleven
public import LangtonAnt.Twelve
public import LangtonAnt.Symmetry
public import Mathlib.Data.Set.Card

/-!
# Undoing moves and counting black squares

Walk backwards from Peiyuan Cai's twelve-square board by running the reversed ant
of `LangtonAnt.State.reverse` forwards. The first reversed read is at (0, -1), before
any flip. The highway below starts after 804 such moves. In every phase its next
104 turns add twelve black squares in total. The count cannot skip any integer on
its way to infinity. Each chosen predecessor has the same future after a finite delay.

The counting argument is from the project's note
[All sizes from twelve up](https://nasqret.github.io/langton/sizes/proof/).
Here we prove the colour count at each phase and use a final rigid motion
to put the ant at the origin facing north. A build including the two inverse certificates
took 5.16 seconds on one processor core with Lean 4.37.1.
-/

@[expose] public section

namespace LangtonAnt

/-- Undoing a single ant move increases or decreases the number of black squares
by exactly one, for any pose and any finite support. -/
theorem card_stepEquiv_symm_black (s : State) (hs : s.black.Finite) :
    (stepEquiv.symm s).black.ncard + 1 = s.black.ncard ∨
      (stepEquiv.symm s).black.ncard = s.black.ncard + 1 := by
  rw [stepEquiv_symm_apply]
  by_cases hx : s.reverse.pos ∈ s.reverse.black
  · exact Or.inl (ncard_step_black_of_mem (s := s.reverse) hs hx)
  · exact Or.inr (ncard_step_black_of_notMem (s := s.reverse) hs hx)

private theorem count_step_unit (u : State) (hu : u.black.Finite) :
    u.black.ncard + 1 = (step u).black.ncard ∨
      u.black.ncard = (step u).black.ncard + 1 := by
  have hv : (step u).black.Finite := finite_black_iterate hu 1
  have h := card_stepEquiv_symm_black (step u) hv
  have he : stepEquiv.symm (step u) = u := stepEquiv.symm_apply_apply u
  rw [he] at h
  exact h

private theorem count_104 (s : State) (hs : s.black.Finite)
    (h : ∀ i, ReadsBlack s (i + 104) ↔ ReadsBlack s i)
    (h0 : (step^[104] s).black.ncard = s.black.ncard + 12)
    (i : ℕ) :
    (step^[i + 104] s).black.ncard = (step^[i] s).black.ncard + 12 := by
  induction i with
  | zero =>
    rw [Nat.zero_add]
    exact h0
  | succ i ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply' step (i + 104),
      Function.iterate_succ_apply' step i]
    have hs₁ := finite_black_iterate hs i
    have hs₂ := finite_black_iterate hs (i + 104)
    by_cases hi : ReadsBlack s i
    · have ha := ncard_step_black_of_mem hs₁ hi
      have hb := ncard_step_black_of_mem hs₂ ((h i).mpr hi)
      omega
    · have ha := ncard_step_black_of_notMem hs₁ hi
      have hb := ncard_step_black_of_notMem hs₂ (fun hr => hi ((h i).mp hr))
      omega

private theorem reach_above (b : State) (hb : b.black.Finite)
    (hi : ∀ i, (step^[i + 804 + 104] b).black.ncard =
      (step^[i + 804] b).black.ncard + 12)
    (n : ℕ) (hn : b.black.ncard ≤ n) :
    ∃ t, (step^[t] b).black.ncard = n := by
  have large : ∀ k : ℕ, k ≤ (step^[k * 104 + 804] b).black.ncard := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [show k.succ * 104 + 804 = k * 104 + 804 + 104 by omega,
        hi (k * 104)]
      omega
  suffices cross : ∀ m : ℕ, n ≤ (step^[m] b).black.ncard →
      ∃ t, (step^[t] b).black.ncard = n by
    exact cross (n * 104 + 804) (large n)
  intro m
  induction m with
  | zero =>
    intro h
    exact ⟨0, Nat.le_antisymm hn h⟩
  | succ m ih =>
    intro h
    by_cases hprev : n ≤ (step^[m] b).black.ncard
    · exact ih hprev
    · refine ⟨m.succ, ?_⟩
      rw [Function.iterate_succ_apply'] at h ⊢
      have hunit := count_step_unit (step^[m] b)
        (finite_black_iterate hb m)
      omega

/-! ### The inverse run and its highway -/

private def launch : Run :=
  ⟨(0, -1), 2, Board.ofList
    [(-2, 1), (1, 9), (1, 11), (2, -11), (2, -3),
      (2, 0), (2, 11), (3, -10), (4, 10), (9, -2), (9, 4), (11, -1)]⟩

private def halfPlane (z : Square) : Bool := decide (17 ≤ z.2 - z.1)

private def later : Run := launch.walk 804

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the 804-step prefix and a complete 104-step period.
private theorem reverse_check : later.checkHighway 104 (-2, 2) halfPlane = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
-- Kernel reduction counts both finite supports after the long reversed walk.
private theorem reverse_count :
    later.black.toList.toFinset.card = 124 ∧
      (later.walk 104).black.toList.toFinset.card = 136 := by
  decide +kernel

private theorem highway_reverse : Highway later.state 104 (-2, 2) := by
  apply Highway.of_check _ reverse_check
  intro z hz
  change decide (17 ≤ z.2 - z.1) = true at hz
  change decide (17 ≤ z.2 + 2 - (z.1 + -2)) = true
  rw [decide_eq_true_eq] at hz ⊢
  omega

private theorem reverse_growth (i : ℕ) :
    (step^[i + 804 + 104] launch.state).black.ncard =
      (step^[i + 804] launch.state).black.ncard + 12 := by
  have h0 : (step^[104] later.state).black.ncard = later.state.black.ncard + 12 := by
    rw [← Run.state_walk, Run.ncard_black_state, Run.ncard_black_state,
      reverse_count.1, reverse_count.2]
  have hi := count_104 later.state (Run.finite_black_state _) highway_reverse.readsBlack h0 i
  unfold later at hi
  rw [Run.state_walk, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at hi
  rwa [add_right_comm i 804 104]

private theorem reaches (n : ℕ) (hn : 12 ≤ n) :
    ∃ t, (step^[t] launch.state).black.ncard = n := by
  apply reach_above _ (Run.finite_black_state _) reverse_growth
  rw [Run.ncard_black_state]
  exact le_trans (by decide +kernel) hn

/-! ### Returning the ant to the origin and the north heading -/

private theorem turn_board (s : State) (hs : s.black.Finite)
    (hp : ¬ EventuallyPeriodic s) :
    s.rotate.black.Finite ∧ s.rotate.black.ncard = s.black.ncard ∧
      ¬ EventuallyPeriodic s.rotate := by
  let rot := fun p : Square => (p.2, -p.1)
  have hi : Function.Injective rot := by
    rintro ⟨x, y⟩ ⟨u, v⟩ he
    simpa [rot, and_comm] using he
  refine ⟨hs.image _, Set.ncard_image_of_injective _ hi, ?_⟩
  exact mt (eventuallyPeriodic_rotate s).mp hp

private theorem turn_to_zero (s : State) (hs : s.black.Finite)
    (hp : ¬ EventuallyPeriodic s) :
    ∃ t : State, t.heading = 0 ∧ t.black.Finite ∧ t.black.ncard = s.black.ncard ∧
      ¬ EventuallyPeriodic t := by
  obtain ⟨h1, he1, hp1⟩ := turn_board s hs hp
  obtain ⟨h2, he2, hp2⟩ := turn_board s.rotate h1 hp1
  obtain ⟨h3, he3, hp3⟩ := turn_board s.rotate.rotate h2 hp2
  have hh : ∀ a : ZMod 4, a = 0 ∨ a + 1 = 0 ∨ a + 1 + 1 = 0 ∨ a + 1 + 1 + 1 = 0 := by
    decide
  rcases hh s.heading with h | h | h | h
  · exact ⟨s, h, hs, rfl, hp⟩
  · exact ⟨s.rotate, h, h1, he1, hp1⟩
  · exact ⟨s.rotate.rotate, h, h2, he2.trans he1, hp2⟩
  · exact ⟨s.rotate.rotate.rotate, h, h3, he3.trans (he2.trans he1), hp3⟩

private theorem normalise (s : State) (hs : s.black.Finite) (hp : ¬ EventuallyPeriodic s) :
    ∃ B : Finset Square, B.card = s.black.ncard ∧ ¬ EventuallyPeriodic (start B) := by
  obtain ⟨t, hh, ht, hc, hp'⟩ := turn_to_zero s hs hp
  let f := fun z : Square => z + -t.pos
  have hi : Function.Injective f := fun _ _ he => add_right_cancel he
  let a := t.translate (-t.pos)
  have he : a.black = f '' t.black := rfl
  have hb : a.black.Finite := ht.image f
  refine ⟨hb.toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card a.black hb, he, Set.ncard_image_of_injective _ hi, hc]
  · have hs' : start (↑hb.toFinset : Set Square) = a := by
      apply State.ext
      · change (0, 0) = t.pos + -t.pos
        exact (add_neg_cancel _).symm
      · exact hh.symm
      · exact hb.coe_toFinset
    rw [hs', show a = t.translate (-t.pos) from rfl, eventuallyPeriodic_translate]
    exact hp'

private theorem undoes (s : State) (t : ℕ) :
    step^[t] (step^[t] s.reverse).reverse = s := by
  induction t with
  | zero => exact s.reverse_reverse
  | succ t ih =>
    rw [Function.iterate_succ_apply' step t s.reverse, Function.iterate_succ_apply,
      step_reverse_step, ih]

/-- For every size at least twelve, some start has a turn sequence without a final
period. In reverse time the ant enters a highway. It gains twelve black squares
per 104 steps, accounting for all intermediate sizes on the way. -/
theorem exists_not_eventuallyPeriodic_of_twelve_le (n : ℕ) (hn : 12 ≤ n) :
    ∃ B : Finset Square, B.card = n ∧ ¬ EventuallyPeriodic (start B) := by
  obtain ⟨t, ht⟩ := reaches n hn
  have he : launch.state = (start Examples.twelve).reverse := by
    apply State.ext
    · rfl
    · rfl
    · change launch.black.toSet = ↑Examples.twelve
      ext z
      simp [launch, Examples.twelve]
  rw [← ht]
  apply normalise (step^[t] launch.state).reverse
  · exact finite_black_iterate (Run.finite_black_state launch) t
  · rw [he, ← eventuallyPeriodic_iterate t, undoes]
    exact Examples.twelve_not_eventuallyPeriodic

/-- For every `n ≥ 9` some set of exactly `n` black squares gives a walk whose turns never become
periodic. So the highway conjecture is false, and nine black squares are enough. -/
theorem exists_not_eventuallyPeriodic (n : ℕ) (hn : 9 ≤ n) :
    ∃ B : Finset Square, B.card = n ∧ ¬ EventuallyPeriodic (start B) := by
  rcases show n = 9 ∨ n = 10 ∨ n = 11 ∨ 12 ≤ n by omega with rfl | rfl | rfl | ht
  · exact ⟨Examples.nine, Examples.card_nine, Examples.nine_not_eventuallyPeriodic⟩
  · exact ⟨Examples.ten, Examples.card_ten, Examples.ten_not_eventuallyPeriodic⟩
  · exact ⟨Examples.eleven, Examples.card_eleven, Examples.eleven_not_eventuallyPeriodic⟩
  · exact exists_not_eventuallyPeriodic_of_twelve_le n ht

end LangtonAnt
