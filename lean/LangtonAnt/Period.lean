/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Highway
public import LangtonAnt.Unbounded
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Ring.Periodic

/-!
# Periodic turns and travelling walks

A period of the turn sequence already gives a period of the headings. Indeed, a half turn
would pair each move with its opposite one period later. A quarter turn would do the same
two periods later. Either would trap the ant on a finite set of squares, contrary to
`infinite_range_pos`. This also rules out zero translation once the headings agree.

* `Highway.of_readsBlack` recovers a highway with the original period, on any colouring.
* `eventuallyPeriodic_iff_exists_highway` allows a finite initial segment.
* `Highway.even_period` and `Highway.even_shift` record the parity constraints.
* `Highway.black_gain` concerns finite black support. Each white read adds one black
  square and turns right. Each black read removes one and turns left. Thus the change
  in the number of black squares tracks the change of heading modulo four.

## Credits

Un-Abel-Ian-One formalized evenness of the period and of the sum of the shift coordinates
in `Lpl/HighwayCycle.lean`, `period_even` and `cycle_trans_even` (12 December 2026).
Atharva Jillhewar's highway paper, revision of 15 July 2026, lines 205–210, states the
stronger conclusion that growth on finite boards is strictly positive and divisible by four.
Here the counting argument proves nonnegativity and divisibility. All proofs below are
independent.

The corresponding source revisions are
* `Un-Abel-Ian-One/langtons-ant-lean`, `6b0e727f195858b2a7067a1436a4a6b0185a4abc`
* `atharva12456/langtons-ant-highway`, `913ec679ef1d6bb10d551791c17500c394a08d36`,
  `paper/main.tex`
-/

public section

open Filter

namespace LangtonAnt

variable {s : State} {p : ℕ} {v : Square}

/-! ### A repeated word of turns -/

private theorem no_closed_track (hp : 0 < p)
    (h : ∀ i, (step^[i + p] s).pos = (step^[i] s).pos) : False := by
  let f (i : ℕ) := (step^[i] s).pos
  have hp' : Function.Periodic f p := h
  apply infinite_range_pos s
  refine ((Set.finite_Iio p).image f).subset ?_
  rintro _ ⟨i, rfl⟩
  refine ⟨i % p, Nat.mod_lt _ hp, ?_⟩
  change f (i % p) = f i
  rw [← hp'.nsmul (i / p) (i % p), smul_eq_mul, mul_comm, Nat.mod_add_div]

private theorem no_half_turn (hp : 0 < p)
    (h : ∀ i, (step^[i + p] s).heading = (step^[i] s).heading + 2) : False := by
  have opposite : ∀ d : ZMod 4, unit (d + 2) = -unit d := by decide
  have paired (i : ℕ) :
      (step^[i + p] s).pos + (step^[i] s).pos = (step^[p] s).pos + s.pos := by
    induction i with
    | zero => rw [Nat.zero_add, Function.iterate_zero_apply]
    | succ i ih =>
      have ht := h (i + 1)
      rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
        step_heading, step_heading] at ht
      rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
        step_pos, step_pos, ht, opposite, add_add_add_comm, neg_add_cancel, add_zero, ih]
  apply no_closed_track (s := s) (add_pos hp hp)
  intro i
  suffices (step^[i + (p + p)] s).pos + (step^[i + p] s).pos =
      (step^[i] s).pos + (step^[i + p] s).pos from add_right_cancel this
  rw [← add_assoc, paired, add_comm (step^[i] s).pos, paired]

private theorem heading_of_reads (hp : 0 < p)
    (h : ∀ i, ReadsBlack s (i + p) ↔ ReadsBlack s i) (i : ℕ) :
    (step^[i + p] s).heading = (step^[i] s).heading := by
  let a := (step^[p] s).heading - s.heading
  have shift (j : ℕ) : (step^[j + p] s).heading = (step^[j] s).heading + a := by
    induction j with
    | zero =>
      dsimp [a]
      rw [Nat.zero_add, add_comm, sub_add_cancel]
    | succ j ih =>
      rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
        step_heading, step_heading]
      by_cases hj : ReadsBlack s j
      · rw [State.turned_of_mem ((h j).mpr hj), State.turned_of_mem hj, ih, add_sub_right_comm]
      · rw [State.turned_of_notMem (mt (h j).mp hj), State.turned_of_notMem hj, ih, add_right_comm]
  have turns : ∀ d : ZMod 4, d = 0 ∨ d = 2 ∨ d + d = 2 := by decide
  rcases turns a with ha | ha | ha
  · rw [shift, ha, add_zero]
  · exact (no_half_turn (s := s) hp fun j => by rw [shift, ha]).elim
  · apply False.elim
    apply no_half_turn (s := s) (add_pos hp hp)
    intro j
    rw [← add_assoc, shift, shift, add_assoc, ha]

/-- Every positive period of the reads is already a period of a translated walk.
This holds for infinite black sets and does not require the least period. -/
theorem Highway.of_readsBlack (hp : 0 < p)
    (h : ∀ i, ReadsBlack s (i + p) ↔ ReadsBlack s i) : ∃ v, Highway s p v := by
  let v := (step^[p] s).pos - s.pos
  have hh := heading_of_reads hp h
  have pos (i : ℕ) : (step^[i + p] s).pos = (step^[i] s).pos + v := by
    induction i with
    | zero =>
      dsimp [v]
      rw [Nat.zero_add, add_comm, sub_add_cancel]
    | succ i ih =>
      have ht := hh (i + 1)
      rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
        step_heading, step_heading] at ht
      rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply',
        step_pos, step_pos, ht, ih, add_right_comm]
  refine ⟨v, hp, ?_, pos, hh, h⟩
  intro hv
  apply no_closed_track (s := s) hp
  intro i
  rw [pos, hv, add_zero]

/-- A highway gives a period of the turns, with no delay. -/
theorem Highway.eventuallyPeriodic (h : Highway s p v) : EventuallyPeriodic s :=
  ⟨p, h.period_pos, Eventually.of_forall h.readsBlack⟩

/-- On finite and infinite boards alike, the ant's turns eventually repeat exactly
when its walk eventually repeats with a nonzero translation. -/
theorem eventuallyPeriodic_iff_exists_highway (s : State) :
    EventuallyPeriodic s ↔ ∃ n p v, Highway (step^[n] s) p v := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨n, hn⟩ := eventually_atTop.mp h
    refine ⟨n, p, Highway.of_readsBlack hp (fun i => ?_)⟩
    rw [readsBlack_iterate, readsBlack_iterate, add_right_comm]
    exact hn (i + n) (Nat.le_add_left _ _)
  · rintro ⟨n, p, v, h⟩
    exact (eventuallyPeriodic_iterate n).mp h.eventuallyPeriodic

/-! ### Parity -/

/-- The heading changes axis at every step and agrees after a period. -/
theorem Highway.even_period (h : Highway s p v) : Even p := by
  have he := heading_parity s p
  have hh : (step^[p] s).heading = s.heading := by simpa using h.heading 0
  rw [hh, eq_comm, add_eq_left] at he
  exact ZMod.natCast_eq_zero_iff_even.mp he

/-- A highway's displacement preserves checkerboard colour. -/
theorem Highway.even_shift (h : Highway s p v) : Even (v.1 + v.2) := by
  have he := pos_parity s p
  have hv : (step^[p] s).pos = s.pos + v := by simpa using h.pos 0
  rw [hv, Prod.fst_add, Prod.snd_add, Int.cast_add, Int.cast_add,
    add_add_add_comm, h.even_period.natCast_zmod_two, add_zero, add_eq_left] at he
  exact ZMod.intCast_eq_zero_iff_even.mp (by rw [Int.cast_add, he])

/-! ### Growth of the black set -/

/-- The signed turn at time `i`, in clockwise quarter turns. -/
private noncomputable def turn (s : State) (i : ℕ) : ℤ :=
  open scoped Classical in if ReadsBlack s i then -1 else 1

private theorem black_step (hs : s.black.Finite) (i : ℕ) :
    ((step^[i + 1] s).black.ncard : ℤ) = (step^[i] s).black.ncard + turn s i := by
  have ht := finite_black_iterate hs i
  rw [Function.iterate_succ_apply']
  by_cases hi : ReadsBlack s i
  · have hc := ncard_step_black_of_mem ht hi
    rw [turn, ite_eq_left hi]
    omega
  · rw [ncard_step_black_of_notMem ht hi, Nat.cast_add, Nat.cast_one, turn, ite_eq_right hi]

private theorem heading_step (s : State) (i : ℕ) :
    (step^[i + 1] s).heading = (step^[i] s).heading + (turn s i : ZMod 4) := by
  rw [Function.iterate_succ_apply', step_heading, turn]
  by_cases hi : ReadsBlack s i
  · rw [State.turned_of_mem hi, ite_eq_left hi, Int.cast_neg, Int.cast_one, sub_eq_add_neg]
  · rw [State.turned_of_notMem hi, ite_eq_right hi, Int.cast_one]

private theorem balance (hs : s.black.Finite) (i : ℕ) :
    ((step^[i] s).black.ncard : ZMod 4) + s.heading =
      (s.black.ncard : ZMod 4) + (step^[i] s).heading := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hc := congrArg (Int.cast : ℤ → ZMod 4) (black_step hs i)
    simp only [Int.cast_natCast, Int.cast_add] at hc
    rw [hc, heading_step, add_right_comm, ih, add_assoc]

private theorem Highway.constant_gain (h : Highway s p v) (hs : s.black.Finite) (i : ℕ) :
    (step^[i + p] s).black.ncard + s.black.ncard =
      (step^[i] s).black.ncard + (step^[p] s).black.ncard := by
  induction i with
  | zero => simp [add_comm]
  | succ i ih =>
    have hr : turn s (i + p) = turn s i := by
      unfold turn
      rw [propext (h.readsBlack i)]
    rw [Nat.succ_add, Nat.succ_eq_add_one]
    have ha := black_step hs (i + p)
    have hb := black_step hs i
    rw [hr] at ha
    omega

/-- Over every period, starting at any phase of the highway, the number of black
squares increases by the same nonnegative multiple of four. See `Highway.black_gain_pos`
in `LangtonAnt.Growth` for strict positivity. -/
theorem Highway.black_gain (h : Highway s p v) (hs : s.black.Finite) :
    ∃ k : ℕ, ∀ i : ℕ,
      (step^[i + p] s).black.ncard = (step^[i] s).black.ncard + 4 * k := by
  classical
  have hex : ∃ m : ℕ, ∃ i : ℕ, (step^[i] s).black.ncard = m := ⟨_, 0, rfl⟩
  obtain ⟨j, hj⟩ := Nat.find_spec hex
  have hmin := Nat.find_min' hex (m := (step^[j + p] s).black.ncard) ⟨j + p, rfl⟩
  have nonneg : s.black.ncard ≤ (step^[p] s).black.ncard := by
    have := h.constant_gain hs j
    omega
  have hb := balance hs p
  have hh : (step^[p] s).heading = s.heading := by simpa using h.heading 0
  rw [hh] at hb
  have hd : 4 ∣ (step^[p] s).black.ncard - s.black.ncard := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub nonneg, sub_eq_zero]
    exact add_right_cancel hb
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, fun i => ?_⟩
  have := h.constant_gain hs i
  omega

end LangtonAnt
