/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Parity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.ByContra

/-!
# An ant needs infinitely many squares

The unboundedness theorem is due to L. A. Bunimovich and S. E. Troubetzkoy,
*Recurrence properties of Lorentz lattice gas cellular automata*, J. Statist. Phys.
**67** (1992), 289–302. For the attribution see D. Gale, J. Propp, S. Sutherland
and S. Troubetzkoy, *Further Travels with My Ant* (1995), the Fundamental Theorem
of Myrmecology and reference 3. The corner argument appears in D. Gale,
*The Industrious Ant*, Math. Intelligencer **15** (1993), no. 2, 55.

Here we take a finite set of least cardinality containing an entire tail, then
maximize the sum of the two coordinates on that set. On any sufficiently late visit
to a maximizing square the incoming axis determines its colour. That square must
be visited again, but its colour will have been flipped. This proof uses neither
repetition of a whole state nor any restriction on the support of the initial ink.

An earlier, independent Lean proof of escape from every finite set is due to
Aether-254, *langtonsant*, commit `1d7e0f29` (21 November 2026), LangtonsAnt.lean,
lines 211–245. No code from that development is used here.
-/

@[expose] public section

namespace LangtonAnt

/-- At a local maximum of coordinate sum along the walk, black is forced for an
arrival from the south and white for an arrival from the west. -/
private theorem corner_black (s : State)
    (hin : s.pos.1 + s.pos.2 ≤ (step s).pos.1 + (step s).pos.2)
    (hout : (step (step s)).pos.1 + (step (step s)).pos.2 ≤
      (step s).pos.1 + (step s).pos.2) :
    (step s).pos ∈ (step s).black ↔ ((step s).heading.val : ZMod 2) = 0 := by
  have up : 0 ≤ (unit (step s).heading).1 + (unit (step s).heading).2 := by
    simp only [step_pos, Prod.fst_add, Prod.snd_add] at hin
    rw [step_heading]
    omega
  have down : (unit (step s).turned).1 + (unit (step s).turned).2 ≤ 0 := by
    rw [step_pos (step s)] at hout
    simp only [Prod.fst_add, Prod.snd_add] at hout
    omega
  have left : ∀ d : ZMod 4, 0 ≤ (unit d).1 + (unit d).2 →
      (unit (d - 1)).1 + (unit (d - 1)).2 ≤ 0 → (d.val : ZMod 2) = 0 := by decide
  have right : ∀ d : ZMod 4, 0 ≤ (unit d).1 + (unit d).2 →
      (unit (d + 1)).1 + (unit (d + 1)).2 ≤ 0 → (d.val : ZMod 2) ≠ 0 := by decide
  constructor
  · intro h
    rw [State.turned_of_mem h] at down
    exact left _ up down
  · intro hv
    by_contra h
    rw [State.turned_of_notMem h] at down
    exact right _ up down hv

/-- A square visited infinitely often cannot maximize the coordinate sum
on a tail of the trajectory. -/
private theorem no_recurrent_corner (s : State) (q : Square) (N : ℕ)
    (bound : ∀ n ≥ N, (step^[n] s).pos.1 + (step^[n] s).pos.2 ≤ q.1 + q.2)
    (returns : ∀ m : ℕ, ∃ n ≥ m, (step^[n] s).pos = q) : False := by
  have forced (n : ℕ) (hn : N + 1 ≤ n) (hp : (step^[n] s).pos = q) :
      q ∈ (step^[n] s).black ↔ ((step^[n] s).heading.val : ZMod 2) = 0 := by
    cases n with
    | zero => omega
    | succ n =>
      have hc := corner_black (step^[n] s)
      simp only [← Function.iterate_succ_apply'] at hc
      rw [hp] at hc
      exact hc (bound n (by omega)) (bound (n + 2) (by omega))
  obtain ⟨i, hi, hq⟩ := returns (N + 1)
  have different (j : ℕ) (hj : i + 1 ≤ j) :
      q ∈ (step^[j] s).black ↔ q ∉ (step^[i] s).black := by
    induction j, hj using Nat.le_induction with
    | base =>
      rw [Function.iterate_succ_apply', ← hq]
      exact pos_mem_step_black
    | succ j hj ih =>
      have ne : (step^[j] s).pos ≠ q := by
        intro he
        have h := forced j (by omega) he
        rw [heading_parity_eq_of_pos_eq (he.trans hq.symm), ← forced i hi hq, ih] at h
        exact iff_not_self h.symm
      rw [Function.iterate_succ_apply', mem_step_black_of_ne ne.symm]
      exact ih
  obtain ⟨j, hj, he⟩ := returns (i + 1)
  have hc := forced j (by omega) he
  rw [heading_parity_eq_of_pos_eq (he.trans hq.symm), ← forced i hi hq, different j hj] at hc
  exact iff_not_self hc.symm

/-- On every colouring, including ones with infinitely many black squares, the ant
visits infinitely many different squares. This does not assert transience. -/
theorem infinite_range_pos (s : State) :
    (Set.range fun n => (step^[n] s).pos).Infinite := by
  classical
  intro hf
  let cover (k : ℕ) := ∃ S : Finset Square, S.card = k ∧
    ∃ M : ℕ, ∀ n ≥ M, (step^[n] s).pos ∈ S
  have hex : ∃ k, cover k := by
    refine ⟨_, hf.toFinset, rfl, 0, fun n _ => ?_⟩
    exact hf.mem_toFinset.mpr ⟨n, rfl⟩
  obtain ⟨S, hS, N, hN⟩ := Nat.find_spec hex
  obtain ⟨q, hq, hm⟩ := S.exists_max_image (fun z => z.1 + z.2) ⟨_, hN N le_rfl⟩
  apply no_recurrent_corner s q N (fun n hn => hm _ (hN n hn))
  intro m
  by_contra! h
  have less : (S.erase q).card < Nat.find hex := by
    rw [← hS]
    exact Finset.card_erase_lt_of_mem hq
  apply Nat.find_min hex less
  refine ⟨S.erase q, rfl, max N m, fun n hn => Finset.mem_erase.mpr ?_⟩
  exact ⟨h n (le_of_max_le_right hn), hN n (le_of_max_le_left hn)⟩

/-- No positive iterate fixes any state. In particular a finite initial pattern
cannot be restored together with the ant's position and heading. -/
theorem step_periodicPts : Function.periodicPts step = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨k, hk, hp⟩ := Function.mem_periodicPts.mp hs
  apply infinite_range_pos s
  refine ((Set.finite_Iio k).image (fun n => (step^[n] s).pos)).subset ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨n % k, Nat.mod_lt _ hk, congrArg State.pos (hp.iterate_mod_apply n)⟩

end LangtonAnt
