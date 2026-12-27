/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.EmptyGrid
public import LangtonAnt.Packed

/-!
# Recognising the empty-grid highway from a finite start

At the supplied time compare the next 104 reads with those on the empty grid starting at 9977.
A matching word alone would be insufficient. The ant might meet another black square farther
along the same diagonal. Use its displacement over these 104 steps to point a copy of the
empty-grid corridor along that diagonal and apply `Highway.of_check`. The two directions of
the support check compare every square in the corridor, including those outside the frame
used for the initial walk.

The supplied step is a witness for `EndsOnHighway`. A successful check need not give the earliest
such witness. A failed check rules out neither a later entry nor a different region.
-/

@[expose] public section

namespace LangtonAnt

namespace KnownHighway

/-- South-west corner of the optional frame for the walk to the proposed entry. -/
def corner : Square := (-64, -64)

/-- Run the prefix with a checked finite frame when possible and use the whole grid otherwise. -/
def reach (xs : List Square) (n : ℕ) : Run :=
  let direct := fun _ : Unit => (Run.start xs).walk n
  if Packed.fits corner xs then
    let r := (Packed.start corner xs).walk n
    if r.valid then r.toRun corner else direct ()
  else direct ()

private theorem reach_eq (xs : List Square) (n : ℕ) :
    reach xs n = (Run.start xs).walk n := by
  dsimp only [reach]
  split
  · rename_i hf
    split
    · rename_i hv
      rw [Packed.toRun_walk _ _ _ hv, Packed.toRun_start hf]
    · rfl
  · rfl

/-- The 104 empty-grid reads from step 9977. An `L` represents black, an `R` white. -/
def pattern : List Bool :=
  ("LRLLRRRRLLRLLRRRRLLRRRRLLRLRRRRLRLLLLRRRRLRRLRRRRLLL" ++
    "LRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRLLR").toList.map (· == 'L')

/-- Check one period of black and white reads before each turn, starting at `r`. -/
def sameWord (r : Run) : Bool :=
  (List.range 104).all fun i => (r.walk i).read == pattern.getD i false

set_option maxRecDepth 1000000 in
private theorem empty_word : sameWord ((Run.start []).walk 9977) = true := by
  rw [← reach_eq]
  decide +kernel

/-- Check for a displacement of two squares on each axis. -/
def diagonal (v : Square) : Bool :=
  decide (v = (-2, -2) ∨ v = (-2, 2) ∨ v = (2, -2) ∨ v = (2, 2))

/-- Rotate the relative position `a` into the empty-grid frame. The rotation is chosen
to send the diagonal shift `v` measured over 104 steps to the south-west shift `(-2,-2)`.
North is up and turns to the right are clockwise, as on the empty grid. -/
def align (v a : Square) : Square :=
  if v = (-2, -2) then a else if v = (-2, 2) then (-a.2, a.1)
  else if v = (2, -2) then (a.2, -a.1) else (-a.1, -a.2)

private theorem align_add {v : Square} (hv : diagonal v = true) (a : Square) :
    align v (a + v) = align v a + (-2, -2) := by
  rw [diagonal, decide_eq_true_eq] at hv
  rcases hv with rfl | rfl | rfl | rfl <;>
    ext <;> simp [align] <;> omega

/-- Does `q` lie in the corridor starting at `p` and pointing along the shift `v`? The origin of
these coordinates is the square under the ant at the beginning of the comparison. -/
def region (p v q : Square) : Bool :=
  let z := align v (q - p)
  decide (-7 ≤ z.2 - z.1 ∧ z.2 - z.1 ≤ 3 ∧ z.2 ≤ 0 ∧
    (z.1 ≤ 0 ∨ (z.1 = 1 ∧ -3 ≤ z.2 ∧ z.2 ≤ -2)))

private theorem region_add (p : Square) {v : Square} (hv : diagonal v = true)
    (q : Square) (hq : region p v q = true) : region p v (q + v) = true := by
  have he : q + v - p = q - p + v := (sub_add_eq_add_sub _ _ _).symm
  dsimp only [region] at hq ⊢
  rw [he, align_add hv, decide_eq_true_eq]
  rw [decide_eq_true_eq] at hq
  simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- At a proposed entry, check the shift, one period of reads and the corridor certificate. -/
def test (r : Run) : Bool :=
  let v := (r.walk 104).pos - r.pos
  diagonal v && (sameWord r && r.checkHighway 104 v (region r.pos v))

private theorem sameWord_iff {r : Run} (h : sameWord r = true) {i : ℕ} (hi : i < 104) :
    ReadsBlack r.state i ↔ pattern.getD i false = true := by
  rw [← Run.read_walk]
  exact Bool.eq_iff_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi)))

private theorem reads_empty (r : Run) (h : test r = true) (i : ℕ) :
    ReadsBlack r.state i ↔ ReadsBlack (start ∅) (9977 + i) := by
  simp only [test, Bool.and_eq_true] at h
  have hh := Highway.of_check (region_add r.pos h.1) h.2.2
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_or_ge i 104 with hi | hi
    · have h0 := sameWord_iff empty_word hi
      have es : (Run.start []).state = start ∅ := by simp [Run.state, Run.start, start]
      rw [Run.state_walk, es, readsBlack_iterate, Nat.add_comm i 9977] at h0
      exact (sameWord_iff h.2.1 hi).trans h0.symm
    · rw [← Nat.sub_add_cancel hi, hh.readsBlack, ← Nat.add_assoc, readsBlack_empty_add]
      exact ih (i - 104) (by omega)

end KnownHighway

open KnownHighway

/-- Check for the known highway at time `n` on a grid with the listed black squares.
Once the ant is on that highway, take the step in the same phase as 9977 on the empty grid.
One occurs in every 104 consecutive steps of the repeating tail. Try each of those steps with
the same list `xs`. The displacement over the following 104 moves determines the orientation.

The prefix uses `Packed` when the board fits in `[-64,63]²` and the ant stays inside `[-63,62]²`
through time `n`. Initial ink outside the frame or a visit to its rim selects the slower
`Run` branch. The final comparison has no frame limit.
A false result says only that this certificate failed at the proposed time.

For `[(0, 0), (0, 1)]` and `n = 19376` the kernel check below takes about eight seconds on one
processor core. For long walks use `set_option maxRecDepth 1000000 in` before the
example. -/
def checkKnownHighway (xs : List Square) (n : ℕ) : Bool := test (reach xs n)

/-- On success, the turns from `n` agree forever with the empty-grid turns from 9977. -/
theorem endsOnHighway_of_check (xs : List Square) (n : ℕ) (h : checkKnownHighway xs n = true) :
    EndsOnHighway (start {z | z ∈ xs}) := by
  rw [checkKnownHighway, reach_eq] at h
  refine ⟨n, fun i => ?_⟩
  have hi := reads_empty _ h i
  rw [Run.state_walk, Run.state_start, readsBlack_iterate, Nat.add_comm i n] at hi
  exact hi

/-- The same certificate for a black set expressed as a finite set. -/
theorem endsOnHighway_of_check_toFinset (xs : List Square) (n : ℕ)
    (h : checkKnownHighway xs n = true) : EndsOnHighway (start ↑xs.toFinset) := by
  have he : (↑xs.toFinset : Set Square) = {z | z ∈ xs} := by ext z; simp
  rw [he]
  exact endsOnHighway_of_check xs n h

-- Two black squares on the same vertical line. One period moves the ant east and south.
set_option maxRecDepth 1000000 in
example : EndsOnHighway (start {z | z ∈ ([(0, 0), (0, 1)] : List Square)}) :=
  endsOnHighway_of_check [(0, 0), (0, 1)] 19376 (by decide +kernel)

end LangtonAnt
