/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Basic

/-!
# Changes of colour off the walk

The two ants start on the same square with the same heading. If all initial colours agree on
the squares read by the first ant, the second makes all the same turns. No information about
the path of the second ant is needed in the hypothesis, and neither black set has to be finite.

For a finite segment, `iterate_step_symmDiff` transports an arbitrary colour difference through
the segment. In particular it describes the full state just before the first read of a square
painted black in advance. For an infinite walk, `readsBlack_congr` and
`EndsOnHighway.insert_of_unread` preserve the observed behaviour.
-/

@[expose] public section

open scoped symmDiff

namespace LangtonAnt

variable {s t : State} {D : Set Square} {z : Square}

private theorem step_symmDiff (h : s.pos ∉ D) :
    step {s with black := s.black ∆ D} = {step s with black := (step s).black ∆ D} := by
  let t := {s with black := s.black ∆ D}
  have ha : t.pos ∈ t.black ↔ s.pos ∈ s.black := by
    simp [t, Set.mem_symmDiff, h]
  have hd : t.turned = s.turned := by
    by_cases hr : s.pos ∈ s.black
    · exact (t.turned_of_mem (ha.mpr hr)).trans (s.turned_of_mem hr).symm
    · exact (t.turned_of_notMem (mt ha.mp hr)).trans (s.turned_of_notMem hr).symm
  change step t = _
  apply State.ext
  · rw [step_pos]
    change s.pos + unit t.turned = s.pos + unit s.turned
    rw [hd]
  · exact hd
  · change (s.black ∆ D) ∆ {s.pos} = (s.black ∆ {s.pos}) ∆ D
    exact symmDiff_right_comm _ _ _

/-- If the ant does not read `D` during the first `n` steps, changing all its colours in advance
leaves the ant in the same pose and changes precisely those colours after the walk. -/
theorem iterate_step_symmDiff {n : ℕ} (h : ∀ i < n, (step^[i] s).pos ∉ D) :
    step^[n] {s with black := s.black ∆ D} =
      {step^[n] s with black := (step^[n] s).black ∆ D} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      step_symmDiff (h n (Nat.lt_succ_self _)), Function.iterate_succ_apply']

/-- Agreement of initial colours along the first `N` reads suffices to give identical turns
at every step before `N`, even if the two walks differ later. -/
theorem readsBlack_congr_of_lt {N : ℕ} (hp : t.pos = s.pos) (hh : t.heading = s.heading)
    (h : ∀ i < N, (step^[i] s).pos ∈ t.black ↔ (step^[i] s).pos ∈ s.black)
    {n : ℕ} (hn : n < N) : ReadsBlack t n ↔ ReadsBlack s n := by
  have ha (i : ℕ) (hi : i < N) : (step^[i] s).pos ∉ s.black ∆ t.black := by
    simp [Set.mem_symmDiff, h i hi]
  have ht : t = {s with black := s.black ∆ (s.black ∆ t.black)} := by
    exact State.ext hp hh (by simp)
  have hi := iterate_step_symmDiff (n := n) (fun i hl => ha i (hl.trans hn))
  unfold ReadsBlack
  rw [ht, hi]
  simp [Set.mem_symmDiff, h n hn]

/-- Initial agreement along one walk ensures identical reads forever. Only the walk from `s`
occurs in the agreement hypothesis. -/
theorem readsBlack_congr (hp : t.pos = s.pos) (hh : t.heading = s.heading)
    (h : ∀ i, (step^[i] s).pos ∈ t.black ↔ (step^[i] s).pos ∈ s.black)
    (n : ℕ) : ReadsBlack t n ↔ ReadsBlack s n :=
  readsBlack_congr_of_lt hp hh (fun i _ => h i) (Nat.lt_succ_self _)

/-- Painting a square black does not affect a turn before the first read of that square. -/
theorem readsBlack_insert_of_lt {N : ℕ} (h : ∀ i < N, (step^[i] s).pos ≠ z)
    {n : ℕ} (hn : n < N) :
    ReadsBlack {s with black := insert z s.black} n ↔ ReadsBlack s n :=
  readsBlack_congr_of_lt (s := s) (t := {s with black := insert z s.black})
    rfl rfl (fun i hi => by simp [h i hi]) hn

/-- Adding a black square outside the whole trajectory leaves each turn unchanged. -/
theorem readsBlack_insert_of_unread (h : ∀ i, (step^[i] s).pos ≠ z) (n : ℕ) :
    ReadsBlack {s with black := insert z s.black} n ↔ ReadsBlack s n :=
  readsBlack_insert_of_lt (N := n + 1) (fun i _ => h i) (Nat.lt_succ_self _)

/-- An additional black square that the walk never reads does not spoil a highway. -/
theorem EndsOnHighway.insert_of_unread (hs : EndsOnHighway s)
    (h : ∀ i, (step^[i] s).pos ≠ z) : EndsOnHighway {s with black := insert z s.black} := by
  obtain ⟨T, hT⟩ := hs
  exact ⟨T, fun i => (readsBlack_insert_of_unread h _).trans (hT i)⟩

end LangtonAnt
