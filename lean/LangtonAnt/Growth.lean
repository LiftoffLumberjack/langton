/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Period
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Growth along a highway

Compare the black sets at two times. On every strictly intermediate column
we count at least two black squares across the two boards, counting a square
on both if it belongs to both. The proof uses a signed count modulo four
and requires no information about intermediate crossings.
For a highway with finite black support, apply the bound over many periods.
The initial ink contributes at most a fixed number of differences. This gives
strict growth even if one of the two displacement coordinates vanishes.

Atharva Jillhewar proves this bound in the corollary *Strand-density bound* (15 July 2026).
[Source, lines 741–759](https://github.com/atharva12456/langtons-ant-highway/blob/913ec679ef1d6bb10d551791c17500c394a08d36/paper/main.tex#L741-L759)
Claude Code and OpenAI Codex wrote the Lean files and reading texts for this library.
A second AI agent reviewed each file.
-/

public section

namespace LangtonAnt

/-! ### A cut through the board -/

/-- The coordinates and heading seen after a clockwise quarter turn when `row` is true. -/
private def view (row : Bool) (z : Square) : Square :=
  if row then (z.2, -z.1) else z

private def offset (row : Bool) : ZMod 4 := if row then 1 else 0

private theorem view_step (row : Bool) (z : Square) (d : ZMod 4) :
    view row (z + unit d) = view row z + unit (d + offset row) := by
  have rotate : ∀ a : ZMod 4, unit (a + 1) = ((unit a).2, -(unit a).1) := by decide
  cases row
  · simp [view, offset]
  · simp [view, offset, rotate, add_comm]

/-- The two signs are distinct modulo four. Their doubles are both two. -/
private def stripe (y : ℤ) : ZMod 4 := if y % 2 = 0 then 1 else -1

private theorem stripe_up (y : ℤ) : stripe (y + 1) = -stripe y := by
  unfold stripe
  split_ifs <;> first | omega | decide

private theorem stripe_down (y : ℤ) : stripe (y + -1) = -stripe y := by
  unfold stripe
  split_ifs <;> first | omega | decide

private theorem stripe_twice (y : ℤ) : stripe y + stripe y = 2 := by
  unfold stripe
  split <;> decide

/-- Off the line only the side matters. At a square on the line the four values
in north, east, south, west order are `w, 0, -w, 2` for `w = stripe z.2`. -/
private def pose (c : ℤ) (z : Square) (d : ZMod 4) : ZMod 4 :=
  if z.1 < c then 0 else if c < z.1 then 2 else (1 - d) * stripe z.2

/-- Pull the pose at arrival back to the departure square, keeping the outgoing
heading. On the line, the coefficient of `stripe` changes from `1 - d` to `3 - d`. -/
private theorem arrival (c : ℤ) (z : Square) (d : ZMod 4) :
    pose c (z + unit d) d =
      if z.1 < c then 0 else if c < z.1 then 2 else (3 - d) * stripe z.2 := by
  have north : unit 0 = (0, 1) := by decide
  have east : unit 1 = (1, 0) := by decide
  have south : unit 2 = (0, -1) := by decide
  have west : unit 3 = (-1, 0) := by decide
  have four : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  rcases four d with rfl | rfl | rfl | rfl
  · rw [north, pose, Prod.fst_add, Prod.snd_add]
    simp [stripe_up, show (3 : ZMod 4) = -1 by decide]
  · rw [east, pose, Prod.fst_add, Prod.snd_add]
    simp only [sub_self, zero_mul, add_zero, show (3 - 1 : ZMod 4) = 2 by decide,
      two_mul, stripe_twice]
    split_ifs <;> first | rfl | omega  -- Moving east.
  · rw [south, pose, Prod.fst_add, Prod.snd_add]
    simp [stripe_down, show (1 - 2 : ZMod 4) = -1 by decide,
      show (3 - 2 : ZMod 4) = 1 by decide]
  · rw [west, pose, Prod.fst_add, Prod.snd_add]
    simp only [sub_self, zero_mul, add_zero, show (1 - 3 : ZMod 4) = 2 by decide,
      two_mul, stripe_twice]
    split_ifs <;> first | rfl | omega  -- Moving west.

private def weight (row : Bool) (c : ℤ) (z : Square) : ZMod 4 :=
  if (view row z).1 = c then stripe (view row z).2 else 0

private def signal (row : Bool) (c : ℤ) (s : State) : ZMod 4 :=
  pose c (view row s.pos) (s.heading + offset row)

private theorem signal_step (row : Bool) (c : ℤ) (s : State) :
    (s.pos ∈ s.black → signal row c (step s) + weight row c s.pos = signal row c s) ∧
    (s.pos ∉ s.black → signal row c (step s) = signal row c s + weight row c s.pos) := by
  simp only [signal, step_pos, step_heading, view_step, arrival, weight]
  unfold pose
  rcases lt_trichotomy (view row s.pos).1 c with h | h | h
  · simp [h, h.ne]
  · have twice := stripe_twice (view row s.pos).2
    rw [← two_mul] at twice
    simp only [h, lt_self_iff_false, ite_true, ite_false]
    constructor
    · intro hb
      rw [State.turned_of_mem hb]
      calc
        _ = (1 - (s.heading + offset row)) * stripe (view row s.pos).2 +
            2 * (2 * stripe (view row s.pos).2) := by ring
        _ = _ := by rw [twice, show (2 * 2 : ZMod 4) = 0 by decide, add_zero]
    · intro hw
      rw [State.turned_of_notMem hw]
      ring
  · simp [h, not_lt_of_ge h.le, h.ne']

private def ink (row : Bool) (c : ℤ) (B : Finset Square) : ZMod 4 :=
  ∑ z ∈ B, weight row c z

/-- A step changes the signed black count by exactly the change of signal. -/
private theorem ink_step (row : Bool) (c : ℤ) {s : State} (hs : s.black.Finite)
    (ht : (step s).black.Finite) :
    ink row c ht.toFinset - signal row c (step s) =
      ink row c hs.toFinset - signal row c s := by
  unfold ink
  by_cases hb : s.pos ∈ s.black
  · have eq : hs.toFinset = insert s.pos ht.toFinset := by
      ext z
      rw [Set.Finite.mem_toFinset, Finset.mem_insert, Set.Finite.mem_toFinset]
      rcases eq_or_ne z s.pos with rfl | hz
      · exact iff_of_true hb (Or.inl rfl)
      · rw [mem_step_black_of_ne hz, or_iff_right hz]
    have hn : s.pos ∉ ht.toFinset := by
      rw [Set.Finite.mem_toFinset, pos_mem_step_black]
      exact not_not.mpr hb
    rw [eq, Finset.sum_insert hn, ← (signal_step row c s).1 hb]
    abel
  · have eq : ht.toFinset = insert s.pos hs.toFinset := by
      ext z
      rw [Set.Finite.mem_toFinset, Finset.mem_insert, Set.Finite.mem_toFinset]
      rcases eq_or_ne z s.pos with rfl | hz
      · rw [pos_mem_step_black]
        exact iff_of_true hb (Or.inl rfl)
      · rw [mem_step_black_of_ne hz, or_iff_right hz]
    rw [eq, Finset.sum_insert (by simpa only [Set.Finite.mem_toFinset] using hb),
      (signal_step row c s).2 hb]
    abel

private theorem ink_walk (row : Bool) (c : ℤ) {s : State} (hs : s.black.Finite) (n : ℕ) :
    ink row c (finite_black_iterate hs n).toFinset - signal row c (step^[n] s) =
      ink row c hs.toFinset - signal row c s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using
      (ink_step row c (finite_black_iterate hs n) _).trans ih

private def width (row : Bool) (c : ℤ) (B : Finset Square) : ℕ :=
  (B.filter fun z => (view row z).1 = c).card

private theorem ink_small {row : Bool} {c : ℤ} {B : Finset Square}
    (h : width row c B ≤ 1) :
    (width row c B = 0 ∧ ink row c B = 0) ∨
    (width row c B = 1 ∧ (ink row c B = 1 ∨ ink row c B = -1)) := by
  let F := B.filter fun z => (view row z).1 = c
  have hw : width row c B = F.card := rfl
  have hi : ink row c B = ∑ z ∈ F, stripe (view row z).2 := by
    simp [F, ink, weight, Finset.sum_filter]
  rw [hw] at h ⊢
  rw [hi]
  rcases Nat.eq_zero_or_pos F.card with hz | hp
  · exact Or.inl ⟨hz, by rw [Finset.card_eq_zero.mp hz, Finset.sum_empty]⟩
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show F.card = 1 by omega)
    rw [hz, Finset.sum_singleton]
    unfold stripe
    split <;> simp

private theorem two_witnesses {row : Bool} {c : ℤ} {A B : Finset Square}
    (h : ink row c B - ink row c A = 2) :
    2 ≤ width row c A + width row c B := by
  by_contra! hsmall
  have ha := ink_small (row := row) (c := c) (B := A) (by omega)
  have hb := ink_small (row := row) (c := c) (B := B) (by omega)
  rcases ha with ⟨ha', ha⟩ | ⟨ha', ha | ha⟩ <;>
    rcases hb with ⟨hb', hb⟩ | ⟨hb', hb | hb⟩
  all_goals first | omega | (rw [ha, hb] at h; exact absurd h (by decide))

private theorem strict_cut {row : Bool} {c : ℤ} {s : State} (hs : s.black.Finite) (n : ℕ)
    (hc : c ∈ Finset.Ioo (min (view row s.pos).1 (view row (step^[n] s).pos).1)
      (max (view row s.pos).1 (view row (step^[n] s).pos).1)) :
    2 ≤ width row c hs.toFinset + width row c (finite_black_iterate hs n).toFinset := by
  apply two_witnesses
  have hi := ink_walk row c hs n
  have hsides : signal row c (step^[n] s) - signal row c s = 2 := by
    obtain ⟨hl, hr⟩ := Finset.mem_Ioo.mp hc
    rcases lt_or_ge (view row s.pos).1 c with h | h
    · have h' : c < (view row (step^[n] s).pos).1 := by omega
      simp [signal, pose, h, h', not_lt_of_ge h'.le]
    · have h' : (view row (step^[n] s).pos).1 < c := by omega
      have hh : c < (view row s.pos).1 := by omega
      simp [signal, pose, hh, not_lt_of_ge hh.le, h', show (-2 : ZMod 4) = 2 by decide]
  rw [← hsides]
  exact sub_eq_sub_iff_add_eq_add.mpr ((sub_eq_sub_iff_add_eq_add.mp hi).trans (add_comm _ _))

private theorem total_width (row : Bool) (C : Finset ℤ) (B : Finset Square) :
    ∑ c ∈ C, width row c B ≤ B.card := by
  unfold width
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  exact Finset.card_filter_le _ _

private theorem walk_bound (row : Bool) {s : State} (hs : s.black.Finite) (n : ℕ) :
    2 * ((view row (step^[n] s).pos).1 - (view row s.pos).1).natAbs ≤
      s.black.ncard + (step^[n] s).black.ncard + 2 := by
  let x := (view row s.pos).1
  let y := (view row (step^[n] s).pos).1
  let C := Finset.Ioo (min x y) (max x y)
  have hc : 2 * C.card ≤ hs.toFinset.card + (finite_black_iterate hs n).toFinset.card := by
    calc
      _ = ∑ _ ∈ C, 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ C, (width row c hs.toFinset +
          width row c (finite_black_iterate hs n).toFinset) :=
        Finset.sum_le_sum fun _ h => strict_cut hs n h
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add (total_width _ _ _) (total_width _ _ _)
  rw [Set.ncard_eq_toFinset_card _ hs, Set.ncard_eq_toFinset_card _ (finite_black_iterate hs n)]
  unfold C at hc
  rw [Int.card_Ioo] at hc
  change 2 * (y - x).natAbs ≤ _
  omega

/-! ### Repeated translations -/

private theorem count_periods {s : State} {p : ℕ} {k : ℕ}
    (hk : ∀ i, (step^[i + p] s).black.ncard =
      (step^[i] s).black.ncard + 4 * k) (n : ℕ) :
    (step^[n * p] s).black.ncard = s.black.ncard + n * (4 * k) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul n p, hk, ih, Nat.succ_mul n (4 * k), add_assoc]

private theorem axis_gain {s : State} {p k : ℕ} {v : Square}
    (h : Highway s p v) (hs : s.black.Finite)
    (hk : ∀ i, (step^[i + p] s).black.ncard = (step^[i] s).black.ncard + 4 * k)
    (row : Bool) : 2 * (view row v).1.natAbs ≤ 4 * k := by
  -- The initial and final boards can each pay the initial count once.
  -- One shortfall per period over this many periods would exhaust that allowance.
  let n := 2 * s.black.ncard + 3
  have move : (view row (step^[n * p] s).pos).1 - (view row s.pos).1 =
      (n : ℤ) * (view row v).1 := by
    have hp : (step^[n * p] s).pos = s.pos + n • v := by
      simpa using h.pos_add_mul 0 n
    rw [hp]
    cases row <;> simp [view, nsmul_eq_mul]
  have hw := walk_bound row hs (n * p)
  rw [move, Int.natAbs_mul, Int.natAbs_natCast, count_periods hk n,
    mul_left_comm (2 : ℕ) n] at hw
  by_contra! hsmall
  have hu := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hsmall)
  rw [Nat.mul_succ] at hu
  unfold n at hw hu
  omega

/-- The constant multiple of four gained in a period is at least twice the
larger absolute coordinate of the displacement. Both signs of each coordinate
are allowed. -/
theorem Highway.black_gain_lower_bound {s : State} {p : ℕ} {v : Square}
    (h : Highway s p v) (hs : s.black.Finite) :
    ∃ k : ℕ, 2 * max v.1.natAbs v.2.natAbs ≤ 4 * k ∧
      ∀ i : ℕ, (step^[i + p] s).black.ncard = (step^[i] s).black.ncard + 4 * k := by
  obtain ⟨k, hk⟩ := h.black_gain hs
  refine ⟨k, ?_, hk⟩
  have hx : 2 * v.1.natAbs ≤ 4 * k := axis_gain h hs hk false
  have hy : 2 * v.2.natAbs ≤ 4 * k := axis_gain h hs hk true
  omega

/-- On a finite black set every highway gains a strictly positive multiple
of four black squares per period, the same at every starting phase. -/
theorem Highway.black_gain_pos {s : State} {p : ℕ} {v : Square}
    (h : Highway s p v) (hs : s.black.Finite) :
    ∃ k : ℕ, 0 < k ∧ ∀ i : ℕ,
      (step^[i + p] s).black.ncard = (step^[i] s).black.ncard + 4 * k := by
  obtain ⟨k, hk, hg⟩ := h.black_gain_lower_bound hs
  refine ⟨k, ?_, hg⟩
  by_contra! hzero
  apply h.shift_ne_zero
  exact Prod.ext (by change v.1 = 0; omega) (by change v.2 = 0; omega)

end LangtonAnt
