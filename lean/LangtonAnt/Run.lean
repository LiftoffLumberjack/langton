/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Basic
public import Mathlib.Basic.Denumerable

/-!
# Computing a finite walk

`Run` stores the black squares of a state as the bits of a natural number. Its operations
need neither an array size nor a promise that the ant stays inside a window. A list of squares
gives the initial black set, and repeats in this list count only once.

A computation of `s.walk n` can be checked by the kernel on closed inputs. Use
`Run.state_walk` to turn its result into a statement about the original dynamics and
`Run.read_walk` for the colour at step `n`.
-/

@[expose] public section

open scoped symmDiff

namespace LangtonAnt

/-- A finite collection of black squares. Bit positions number the squares of the whole grid. -/
@[ext]
structure Board where
  /-- Bit `k` records the colour of the square with label `k`. -/
  bits : ℕ

namespace Board

/-- Query the colour of a square, returning `true` for black. -/
def mem (b : Board) (q : Square) : Bool := Nat.testBit b.bits (Denumerable.eqv Square q)

/-- The set of squares whose bits are on. -/
def toSet (b : Board) : Set Square := {q | b.mem q}

/-- A query gives exactly the colour in the corresponding set. -/
@[simp] theorem mem_toSet {b : Board} {q : Square} : q ∈ b.toSet ↔ b.mem q = true := Iff.rfl

/-- Start with precisely the given squares black, ignoring repeated entries. -/
def ofList (xs : List Square) : Board :=
  ⟨xs.foldr (fun q b => b ||| (1 <<< Denumerable.eqv Square q)) 0⟩

/-- Flip one square of the board. -/
def flip (b : Board) (q : Square) : Board := ⟨b.bits ^^^ (1 <<< Denumerable.eqv Square q)⟩

/-- All the black squares in increasing order of their bit positions. -/
def toList (b : Board) : List Square :=
  ((List.range (b.bits.log2 + 1)).filter b.bits.testBit).map (Denumerable.eqv Square).symm

/-- The order and multiplicity of the input squares do not matter. -/
@[simp] theorem toSet_ofList (xs : List Square) :
    (ofList xs).toSet = {q | q ∈ xs} := by
  ext q
  simp only [Set.mem_ofPred_eq, mem_toSet, mem, ofList]
  induction xs with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, (Denumerable.eqv Square).injective.eq_iff,
      List.mem_cons]
    exact or_comm.trans (or_congr_left eq_comm)

/-- Flipping a square changes its membership and preserves every other colour. -/
@[simp] theorem toSet_flip (b : Board) (q : Square) : (b.flip q).toSet = b.toSet ∆ {q} := by
  ext z
  rw [mem_toSet, Set.mem_symmDiff]
  simp only [mem, flip]
  rw [Nat.one_shiftLeft, Nat.testBit_xor, Nat.testBit_two_pow]
  rcases eq_or_ne q z with rfl | h
  · simp [mem]
  · have hn := (Denumerable.eqv Square).injective.ne h
    simp [mem, hn, h.symm]

/-- The list of black squares contains exactly the elements of the black set. -/
@[simp] theorem mem_toList {b : Board} {q : Square} : q ∈ b.toList ↔ q ∈ b.toSet := by
  simp only [toList, List.mem_map, List.mem_filter, List.mem_range, mem_toSet, mem]
  constructor
  · rintro ⟨i, ⟨_, hi⟩, rfl⟩
    simpa using hi
  · intro h
    refine ⟨Denumerable.eqv Square q, ⟨?_, h⟩, (Denumerable.eqv Square).symm_apply_apply _⟩
    by_contra! hle
    have hz := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := b.bits))
        (Nat.pow_le_pow_right Nat.zero_lt_two hle))
    simp [h] at hz

end Board

/-- A computable ant with a finite set of black squares. -/
@[ext]
structure Run where
  /-- The square the ant is about to read. -/
  pos : Square
  /-- The heading before turning on this square. -/
  heading : ZMod 4
  /-- The black squares before the ant flips the current colour. -/
  black : Board

namespace Run

/-- Put the ant at the origin facing north, with black squares given by a list. -/
def start (xs : List Square) : Run := ⟨(0, 0), 0, Board.ofList xs⟩

/-- Interpret a computation as a state of the ant on the infinite grid. -/
def state (s : Run) : State := ⟨s.pos, s.heading, s.black.toSet⟩

/-- The black set of the state represented by a computable walk is finite. -/
theorem finite_black_state (r : Run) : r.state.black.Finite := by
  apply Set.Finite.subset r.black.toList.toFinset.finite_toSet
  intro z hz
  rw [Finset.mem_coe, List.mem_toFinset, Board.mem_toList]
  exact hz

/-- Count a state's black squares by counting the distinct entries in its board list. -/
theorem ncard_black_state (r : Run) :
    r.state.black.ncard = r.black.toList.toFinset.card := by
  have he : r.state.black = ↑r.black.toList.toFinset := by
    ext z
    rw [Finset.mem_coe, List.mem_toFinset, Board.mem_toList]
    rfl
  rw [he, Set.ncard_coe_finset]

/-- Read the current colour without moving. -/
def read (s : Run) : Bool := s.black.mem s.pos

/-- One step, using the old colour to choose the turn. -/
def step (s : Run) : Run :=
  let d := if s.read then s.heading - 1 else s.heading + 1
  ⟨s.pos + unit d, d, s.black.flip s.pos⟩

/-- The configuration after exactly `n` steps. At zero steps the ant reads nothing. -/
def walk (s : Run) : ℕ → Run
  | 0 => s
  | n + 1 => (walk s n).step

/-- The list of initially black squares specifies the starting state. -/
@[simp] theorem state_start (xs : List Square) :
    (start xs).state = LangtonAnt.start {q | q ∈ xs} := by
  simp [state, start, LangtonAnt.start]

/-- The Boolean read agrees with the colour under the ant. -/
theorem read_iff (s : Run) : s.read = true ↔ s.pos ∈ s.state.black := Iff.rfl

/-- A single computed step implements turn, flip and move in this order. -/
@[simp] theorem state_step (s : Run) : s.step.state = LangtonAnt.step s.state := by
  have hd : (if s.read then s.heading - 1 else s.heading + 1) = s.state.turned := by
    split
    · exact (s.state.turned_of_mem ((read_iff s).mp ‹_›)).symm
    · exact (s.state.turned_of_notMem (mt (read_iff s).mpr ‹_›)).symm
  simp only [step, state, LangtonAnt.step, Board.toSet_flip]
  rw [hd]
  rfl

/-- Computing zero steps returns the original configuration. -/
@[simp] theorem walk_zero (s : Run) : s.walk 0 = s := rfl

/-- A walk of `n + 1` steps ends with one step after the first `n`. -/
theorem walk_succ (s : Run) (n : ℕ) : s.walk (n + 1) = (s.walk n).step := rfl

/-- The computed walk agrees with the iterated step on all three parts of the state. -/
theorem state_walk (s : Run) (n : ℕ) :
    (s.walk n).state = LangtonAnt.step^[n] s.state := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk_succ, state_step, ih, Function.iterate_succ_apply']

/-- After `n` steps the read is black exactly when the ant turns left in step `n`. -/
theorem read_walk (s : Run) (n : ℕ) :
    (s.walk n).read = true ↔ ReadsBlack s.state n := by
  rw [read_iff, ReadsBlack, ← state_walk]
  rfl

end Run
end LangtonAnt
