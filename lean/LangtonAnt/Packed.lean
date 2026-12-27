/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Run

/-!
# A finite walk in a single natural number

To check a long walk, choose a square `o` for the south-west corner of a 128 by 128 frame.
Check `Packed.fits o xs` at the start and `Packed.valid` at the end. On reaching the outermost
row or column the check fails permanently. A failure says nothing about the actual walk.
On success `Packed.toRun_walk` recovers the configuration on the whole grid and
`Packed.read_walk` recovers every colour that the ant read.

The low 16 bits store a square number and a heading. Number the squares by rows, from west
to east and then from south to north. Bit `16 + i` gives the colour of square `i`. The two
turns differ by two modulo four. The four possible displacements fit into a small table.
The evaluator uses operations on natural numbers that the kernel can reduce directly.
-/

@[expose] public section

namespace LangtonAnt

/-- A word containing the board, the ant's square and its heading. -/
def Packed := ℕ

namespace Packed

/-- The square with number `i`, in the frame with south-west corner `o`. -/
def cell (o : Square) (i : ℕ) : Square :=
  (o.1 + (i % 128 : ℕ), o.2 + (i / 128 : ℕ))

/-- The number of `q` when `q` belongs to the frame. -/
def slot (o q : Square) : ℕ :=
  (q.1 - o.1).toNat + 128 * (q.2 - o.2).toNat

/-- The starting position and every black square lie in the frame. -/
def fits (o : Square) (xs : List Square) : Bool :=
  ((0, 0) :: xs).all fun q => decide (o.1 ≤ q.1 ∧ q.1 < o.1 + 128 ∧
    o.2 ≤ q.2 ∧ q.2 < o.2 + 128)

/-- Encode the start on `xs`. First check `fits o xs` to rule out truncation. -/
def start (o : Square) (xs : List Square) : Packed :=
  let b := xs.foldr (fun q w => w ||| (1 <<< slot o q)) 0
  (b <<< 16) + 4 * slot o (0, 0)

/-- Index of the square the ant is about to read. -/
def index (s : Packed) : ℕ :=
  let w : ℕ := s
  (w % 65536) / 4

/-- The numbers of the black squares. Skip an entire row whenever all its bits are zero. -/
def blackSlots (b : ℕ) : List ℕ :=
  (List.range 128).flatMap fun r =>
    let row := (b >>> (r * 128)) % (2 ^ 128)
    if row == 0 then [] else
    ((List.range 128).filter row.testBit).map (fun x => r * 128 + x)

/-- Convert all three parts of the word to the unbounded representation.
The corner must be the one used for encoding. -/
def toRun (s : Packed) (o : Square) : Run :=
  let w : ℕ := s
  let b := w >>> 16
  let xs := (blackSlots b).map (cell o)
  ⟨cell o s.index, ((w % 4 : ℕ) : ZMod 4), Board.ofList xs⟩

/-- Read the colour under the ant. As in `Run`, true means black. -/
def read (s : Packed) : Bool :=
  let w : ℕ := s
  (w >>> 16).testBit s.index

/-- The 126 interior rows of 126 bits each, separated by two clear columns. -/
def interior : ℕ :=
  let row := ((1 <<< 126) - 1) * 2
  let rows := ((1 <<< (128 * 126)) - 1) / ((1 <<< 128) - 1)
  (row * rows) <<< 128

/-- Is there a margin of at least one square on all sides of the current position? -/
def valid (s : Packed) : Bool := ((interior >>> s.index) % 2) == 1

/-- Take one guarded step. Multiplication by the guard sends a failure to zero.
The four entries of the table are the change in square number times four, plus
the new heading, with a bias of 512 so that every entry is nonnegative. -/
def step (s : Packed) : Packed :=
  let w : ℕ := s
  let p := w % 65536
  let i := p / 4
  let b := w >>> 16
  let d := (p % 4 + 1 + 2 * ((b >>> i) % 2)) % 4
  let table : ℕ := 1024 + (517 <<< 12) + (2 <<< 24) + (511 <<< 36)
  let pose := 4 * i + ((table >>> (12 * d)) % 4096) - 512
  ((interior >>> i) % 2) * (((b ^^^ (1 <<< i)) <<< 16) + pose)

/-- Iterate the guarded evaluation for `n` steps. Check `valid` once at the end. -/
def walk (s : Packed) : ℕ → Packed
  | 0 => s
  | n + 1 => (walk s n).step

private theorem slot_cell (o : Square) (i : ℕ) : slot o (cell o i) = i := by
  simp only [slot, cell]
  omega

private theorem slot_spec (o q : Square)
    (h : o.1 ≤ q.1 ∧ q.1 < o.1 + 128 ∧ o.2 ≤ q.2 ∧ q.2 < o.2 + 128) :
    slot o q < 16384 ∧ cell o (slot o q) = q := by
  simp only [slot, cell, Prod.ext_iff]
  constructor
  · omega
  · constructor <;> omega

private theorem cell_inj {o : Square} {i j : ℕ} : cell o i = cell o j ↔ i = j :=
  ⟨fun h => by simpa only [slot_cell] using congrArg (slot o) h, congrArg (cell o)⟩

private theorem index_lt (s : Packed) : s.index < 16384 := by
  dsimp only [index]
  omega

private theorem mem_blackSlots {i b : ℕ} :
    i ∈ blackSlots b ↔ i < 16384 ∧ b.testBit i = true := by
  simp only [blackSlots, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨r, hr, hm⟩
    split at hm
    · simp at hm
    · obtain ⟨x, hxf, rfl⟩ := List.mem_map.mp hm
      obtain ⟨hx, he⟩ := List.mem_filter.mp hxf
      rw [List.mem_range] at hx
      rw [Nat.testBit_mod_two_pow, decide_eq_true hx, Bool.true_and,
        Nat.testBit_shiftRight] at he
      exact ⟨by omega, he⟩
  · rintro ⟨hi, he⟩
    refine ⟨i / 128, by omega, ?_⟩
    have hx : ((b >>> (i / 128 * 128)) % 2 ^ 128).testBit (i % 128) = true := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (Nat.mod_lt i (by decide : 0 < 128)),
        Bool.true_and, Nat.testBit_shiftRight, show i / 128 * 128 + i % 128 = i by omega]
      exact he
    split
    · rename_i h
      rw [beq_iff_eq.mp h, Nat.zero_testBit] at hx
      contradiction
    · exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hx⟩, by omega⟩

private def decode (o : Square) (b : ℕ) : Board :=
  Board.ofList ((blackSlots b).map (cell o))

private theorem mem_decode {o q : Square} {b : ℕ} :
    q ∈ (decode o b).toSet ↔ ∃ i < 16384, b.testBit i = true ∧ cell o i = q := by
  simp only [decode, Board.toSet_ofList, Set.mem_ofPred_eq, List.mem_map, mem_blackSlots,
    and_assoc]

private theorem at_cell (o : Square) (b i : ℕ) (hi : i < 16384) :
    cell o i ∈ (decode o b).toSet ↔ b.testBit i = true := by
  rw [mem_decode]
  constructor
  · rintro ⟨j, _, hj, e⟩
    rwa [← cell_inj.mp e]
  · exact fun h => ⟨i, hi, h, rfl⟩

private theorem board_eq {b c : Board} (h : ∀ q : Square, q ∈ b.toSet ↔ q ∈ c.toSet) :
    b = c := by
  apply Board.ext
  apply Nat.eq_of_testBit_eq
  intro i
  obtain ⟨q, rfl⟩ := (Denumerable.eqv Square).surjective i
  exact Bool.eq_iff_iff.mpr (h q)

private theorem unpack (o : Square) (b i d : ℕ) (hi : i < 16384) (hd : d < 4) :
    toRun ((b <<< 16) + (4 * i + d)) o = ⟨cell o i, d, decode o b⟩ := by
  have hb : ((b <<< 16) + (4 * i + d)) >>> 16 = b := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  have hp : index ((b <<< 16) + (4 * i + d)) = i := by
    dsimp only [index]
    rw [Nat.shiftLeft_eq]
    omega
  have he : ((b <<< 16) + (4 * i + d)) % 4 = d := by
    rw [Nat.shiftLeft_eq]
    omega
  simp only [toRun, hb, hp, he, decode]

private def ink (o : Square) (xs : List Square) : ℕ :=
  xs.foldr (fun q w => w ||| (1 <<< slot o q)) 0

private theorem ink_bit (o : Square) (xs : List Square) (i : ℕ) :
    (ink o xs).testBit i = true ↔ ∃ q ∈ xs, slot o q = i := by
  unfold ink
  induction xs with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq]
    simp only [List.mem_cons]
    constructor
    · rintro (h | h)
      · obtain ⟨z, hz, he⟩ := h
        exact ⟨z, .inr hz, he⟩
      · exact ⟨q, .inl rfl, h⟩
    · rintro ⟨z, rfl | hz, he⟩
      · exact .inr he
      · exact .inl ⟨z, hz, he⟩

/-- A successful fit check gives exactly the desired pose and board, also for lists with
repeated squares. -/
theorem toRun_start {o : Square} {xs : List Square} (h : fits o xs = true) :
    (start o xs).toRun o = Run.start xs := by
  simp only [fits, List.all_eq_true, List.mem_cons, decide_eq_true_eq] at h
  obtain ⟨h0, e0⟩ := slot_spec o (0, 0) (h _ (.inl rfl))
  change toRun ((ink o xs <<< 16) + (4 * slot o (0, 0) + 0)) o = _
  rw [unpack _ _ _ _ h0 (by decide), e0, Nat.cast_zero]
  unfold Run.start
  apply congrArg (Run.mk (0, 0) 0)
  apply board_eq
  intro q
  rw [mem_decode, Board.toSet_ofList, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, _, hi, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (ink_bit o xs i).mp hi
    rw [(slot_spec o z (h _ (.inr hz))).2]
    exact hz
  · intro hq
    obtain ⟨h1, e1⟩ := slot_spec o q (h q (.inr hq))
    exact ⟨_, h1, (ink_bit o xs _).mpr ⟨q, hq, rfl⟩, e1⟩

private theorem row_check : ∀ r : Fin 128,
    (interior >>> (128 * r.val)) % 2 ^ 128 =
      if r.val = 0 ∨ r.val = 127 then 0 else (1 <<< 127) - 2 := by
  decide +kernel

private theorem column_check : ∀ x : Fin 128,
    Nat.testBit ((1 <<< 127) - 2) x.val = true → 0 < x.val ∧ x.val < 127 := by
  decide +kernel

private theorem guard_ok (s : Packed) (h : s.valid = true) :
    0 < s.index % 128 ∧ s.index % 128 < 127 ∧
    0 < s.index / 128 ∧ s.index / 128 < 127 := by
  let i := s.index
  have hi : i < 16384 := index_lt s
  let r : Fin 128 := ⟨i / 128, by omega⟩
  let x : Fin 128 := ⟨i % 128, by omega⟩
  have hbit : interior.testBit i = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    simpa only [valid, beq_iff_eq, Nat.shiftRight_eq_div_pow] using h
  have hx : ((interior >>> (128 * r.val)) % 2 ^ 128).testBit x.val = true := by
    rw [Nat.testBit_mod_two_pow, decide_eq_true x.isLt, Bool.true_and,
      Nat.testBit_shiftRight, show 128 * r.val + x.val = i by dsimp [r, x]; omega]
    exact hbit
  rw [row_check] at hx
  split at hx
  · simp at hx
  · obtain ⟨hx0, hx1⟩ := column_check x hx
    have hr : ¬(r.val = 0 ∨ r.val = 127) := by assumption
    change 0 < x.val ∧ x.val < 127 ∧ 0 < r.val ∧ r.val < 127
    exact ⟨hx0, hx1, by omega, by omega⟩

private theorem prior (s : Packed) (h : s.step.valid = true) : s.valid = true := by
  by_contra he
  have hz : (interior >>> s.index) % 2 = 0 := by
    simp only [valid, beq_iff_eq] at he
    omega
  have heq : s.step = (0 : ℕ) := by
    unfold step
    change (interior >>> s.index) % 2 * _ = 0
    rw [hz, zero_mul]
  rw [heq] at h
  exact (by decide +kernel : valid (0 : ℕ) ≠ true) h

/-- If the final range check succeeds, the check succeeds at every earlier time. -/
theorem valid_of_le {s : Packed} {i n : ℕ} (h : (s.walk n).valid = true) (hle : i ≤ n) :
    (s.walk i).valid = true := by
  induction n with
  | zero => rwa [Nat.eq_zero_of_le_zero hle]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hle with he | hl
    · rwa [he]
    · exact ih (prior _ h) (Nat.le_of_lt_succ hl)

private theorem read_eq (s : Packed) (o : Square) : s.read = (s.toRun o).read := by
  let w : ℕ := s
  apply Bool.eq_iff_iff.mpr
  exact (at_cell o (w >>> 16) s.index (index_lt s)).symm

private theorem decode_flip (o : Square) (b i : ℕ) (hi : i < 16384) :
    decode o (b ^^^ (1 <<< i)) = (decode o b).flip (cell o i) := by
  apply board_eq
  intro q
  rw [Board.toSet_flip, Set.mem_symmDiff]
  by_cases h : q = cell o i
  · subst q
    rw [at_cell o _ _ hi, at_cell o _ _ hi, Nat.testBit_xor, Nat.one_shiftLeft,
      Nat.testBit_two_pow]
    simp
  · simp only [Set.mem_singleton_iff, h, false_and, or_false, not_false_eq_true, and_true]
    rw [mem_decode, mem_decode]
    refine exists_congr fun j => and_congr_right fun _ => ?_
    by_cases hj : i = j
    · subst j
      simp only [Ne.symm h, and_false]
    · rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false hj]
      simp

private theorem next_heading : ∀ a : Fin 4, ∀ b : Fin 2,
    (((a.val + 1 + 2 * b.val) % 4 : ℕ) : ZMod 4) =
    if b.val = 1 then (a.val : ZMod 4) - 1 else (a.val : ZMod 4) + 1 := by decide

private def offset (d : ℕ) : ℕ :=
  let table : ℕ := 1024 + (517 <<< 12) + (2 <<< 24) + (511 <<< 36)
  (table >>> (12 * d)) % 4096

private theorem move (o : Square) (i d : ℕ)
    (hi : 0 < i % 128 ∧ i % 128 < 127 ∧ 0 < i / 128 ∧ i / 128 < 127)
    (hd : d < 4) :
    ∃ j < 16384, 4 * i + offset d - 512 = 4 * j + d ∧
      cell o j = cell o i + unit (d : ZMod 4) := by
  have ht : ∀ a : Fin 4,
      (offset a.val, unit (a.val : ZMod 4)) =
      if a.val = 0 then (1024, (0, 1)) else if a.val = 1 then (517, (1, 0))
      else if a.val = 2 then (2, (0, -1)) else (511, (-1, 0)) := by decide
  have h := ht ⟨d, hd⟩
  dsimp only at h
  refine ⟨if d = 0 then i + 128 else if d = 1 then i + 1
          else if d = 2 then i - 128 else i - 1, ?_⟩
  have he := Nat.mod_add_div i 128
  split_ifs at h ⊢ <;> rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2] <;>
    simp only [cell, Prod.ext_iff, Prod.fst_add, Prod.snd_add] <;> omega

private theorem toRun_step (s : Packed) (o : Square) (h : s.valid = true) :
    s.step.toRun o = (s.toRun o).step := by
  let w : ℕ := s
  let b := w >>> 16
  let i := s.index
  let p := w % 65536
  let t := (b >>> i) % 2
  let d := (p % 4 + 1 + 2 * t) % 4
  have hd : d < 4 := Nat.mod_lt _ (by decide)
  have hc : (d : ZMod 4) =
      if (s.toRun o).read then (s.toRun o).heading - 1 else (s.toRun o).heading + 1 := by
    rw [← read_eq]
    change (d : ZMod 4) =
      if b.testBit i then ((w % 4 : ℕ) : ZMod 4) - 1 else ((w % 4 : ℕ) : ZMod 4) + 1
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow,
      show w % 4 = p % 4 by unfold p; omega]
    exact next_heading ⟨p % 4, by omega⟩ ⟨t, by unfold t; omega⟩
  have ho : (interior >>> i) % 2 = 1 := (beq_iff_eq.mp h)
  obtain ⟨j, hj, he, hjp⟩ := move o i d (guard_ok s h) hd
  change toRun (((interior >>> i) % 2) *
    (((b ^^^ (1 <<< i)) <<< 16) + (4 * i + offset d - 512))) o = _
  rw [ho, one_mul, he, unpack _ _ _ _ hj hd, hjp, decode_flip _ _ _ (index_lt s)]
  unfold Run.step
  rw [← hc]
  rfl

/-- A successful final check certifies the exact pose and colours on the whole grid. -/
theorem toRun_walk (s : Packed) (o : Square) (n : ℕ) (h : (s.walk n).valid = true) :
    (s.walk n).toRun o = (s.toRun o).walk n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hv := prior (s.walk n) h
    rw [walk, Run.walk_succ, toRun_step _ _ hv, ih hv]

/-- At each checked time the Boolean read agrees with the unbounded computation. -/
theorem read_walk (s : Packed) (o : Square) (n : ℕ) (h : (s.walk n).valid = true) :
    (s.walk n).read = ((s.toRun o).walk n).read := by
  rw [read_eq _ o, toRun_walk _ _ _ h]

end Packed
end LangtonAnt
