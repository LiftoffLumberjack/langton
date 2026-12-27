/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Fold
public import LangtonAnt.Run

/-!
# Double laps with lengthening walls

The theorem `LangtonAnt.Spiral.not_eventuallyPeriodic` turns a successful Boolean check
into a statement about every turn of the actual ant after an arbitrary finite prefix.
The script `scripts/spiral.py` searches for a certificate and writes the Lean file.
Only spirals built from the 32 turns of `LangtonAnt.Spiral.wall` have such a certificate.

The certificate is split into four parts.

* The proposed start pose is reached by computing the initial walk and checking one lap.
* In the prescribed laps each leg ends in a fixed joint after a growing wall.
  The endpoint is affine in the lap number. Two pose checks give closure at every lap.
* At every square the ordered list of turns in the next lap is the list from its
  folded image on the preceding lap. A discrepancy in the colours of the two boards
  is unchanged by identical lists of flips. The finite discrepancy check excludes
  those squares from every future visit, so the proposed words are actual reads.
* If the turns had a final period `p`, shifting the first joint back across `p`
  complete copies of the wall would preserve its first 32 reads. Their mismatch
  is part of the certificate.

The ant's step order matters even when the fold identifies several letters.
We retain one list of reads *in time order* at every fixed position. For a wall
a square can be read in up to two adjacent copies. Its visit to the advancing
end precedes any visit to the trailing end. This order is independent of the lap.

This construction uses the folding induction and the double-lap convention
described in the module text of `LangtonAnt.Fold`.
-/

@[expose] public section

namespace LangtonAnt

/-- One wall followed by its fixed joint. The number of copies at lap
`m` is `copies + growth * m`. -/
structure Spiral.Leg where
  /-- Number of wall copies on lap zero. -/
  copies : ℕ
  /-- Additional copies on each new lap. -/
  growth : ℕ
  /-- Remaining turns, up to the beginning of the next wall. -/
  joint : List Bool

/-- A certificate for the eventual double laps of an ant. -/
structure Spiral where
  /-- Number of moves before the repeated pattern starts. -/
  onset : ℕ
  /-- Fold from each lap onto its predecessor. -/
  fold : Fold
  /-- Walls and their connecting joints in time order. -/
  legs : List Spiral.Leg

namespace Spiral

/-- Decode wall and joint words for the spiral certificate. An `L` is a black read
and a left turn. An `R` is a white read and a right turn. Only uppercase `L` is black. Every other
character maps to white. The generator accepts only uppercase `L` and `R`. -/
def letters (w : String) : List Bool := w.toList.map (· == 'L')

/-- The 32 turns of a basic wall. Black is `true`. With heading north
the net displacement is four squares to the west. -/
def wall : List Bool :=
  [false, false, false, true, false, true, true, true, true, false,
    false, false, false, true, false, true, true, true, true, false,
    true, false, false, false, false, true, true, true, true, false,
    true, false]

private def copiesOf (w : List Bool) (n : ℕ) : List Bool :=
  (List.replicate n w).flatten

private theorem copies_zero (w : List Bool) : copiesOf w 0 = [] := rfl

private theorem copies_succ (w : List Bool) (n : ℕ) :
    copiesOf w (n + 1) = w ++ copiesOf w n := by
  simp only [copiesOf, List.replicate_succ, List.flatten_cons]

/-- Wall copies and prescribed joint on lap `m`. Part of the spiral certificate.
For the resulting theorem start at `Spiral.not_eventuallyPeriodic`. -/
def piece (l : Leg) (m : ℕ) : List Bool :=
  (List.replicate (l.copies + l.growth * m) wall).flatten ++ l.joint

/-- All the colours in double lap `m`, starting from lap zero at `onset`. -/
def lap (c : Spiral) (m : ℕ) : List Bool :=
  c.legs.flatMap fun l => piece l m

/-! ### Reading one square throughout a route -/

private abbrev Reads := List (Square × Bool)

private def visits (t : Reads) (z : Square) : List Bool :=
  t.filterMap fun e => if e.1 = z then some e.2 else none

private theorem visits_append (u v : Reads) (z : Square) :
    visits (u ++ v) z = visits u z ++ visits v z :=
  List.filterMap_append

/-- The turn prescribed by a certificate letter, without looking up a board.
See `Spiral.not_eventuallyPeriodic` for the implication of a successful check. -/
def nextHeading (h : ZMod 4) (b : Bool) : ZMod 4 :=
  if b then h - 1 else h + 1

/-- The certificate's list of reads with absolute positions in time order.
The main theorem is `Spiral.not_eventuallyPeriodic`. -/
def draw (p : Square) (h : ZMod 4) : List Bool → List (Square × Bool)
  | [] => []
  | b :: w =>
    let k := nextHeading h b
    (p, b) :: draw (p + unit k) k w

private def follow (s : State) : List Bool → Prop
  | [] => True
  | b :: bs => (b = true ↔ s.pos ∈ s.black) ∧ follow (step s) bs

private def colours (b : Prop) : List Bool → Prop
  | [] => True
  | c :: cs => (c = true ↔ b) ∧ colours (¬ b) cs

private def finish (b : Prop) : List Bool → Prop
  | [] => b
  | _ :: cs => finish (¬ b) cs

private theorem forced {s : State} {b : Bool} (h : b = true ↔ s.pos ∈ s.black) :
    nextHeading s.heading b = s.turned := by
  by_cases hx : s.pos ∈ s.black
  · rw [State.turned_of_mem hx, nextHeading, h.mpr hx]
    rfl
  · exact (ite_eq_right (mt h.mp hx)).trans (State.turned_of_notMem hx).symm

private theorem follows_iff (s : State) (w : List Bool) :
    follow s w ↔ ∀ z, colours (z ∈ s.black) (visits (draw s.pos s.heading w) z) := by
  induction w generalizing s with
  | nil => simp [follow, draw, visits, colours]
  | cons b w ih =>
    rw [follow]
    have first : (∀ z, colours (z ∈ s.black) (visits (draw s.pos s.heading (b :: w)) z)) →
        (b = true ↔ s.pos ∈ s.black) := by
      intro h
      have h' := h s.pos
      simp only [draw, visits, List.filterMap_cons, ↓reduceIte, colours] at h'
      exact h'.1
    have rest (hb : b = true ↔ s.pos ∈ s.black) :
        (∀ z, colours (z ∈ s.black) (visits (draw s.pos s.heading (b :: w)) z)) ↔
          follow (step s) w := by
      rw [ih]
      apply forall_congr'
      intro z
      by_cases hz : s.pos = z
      · subst z
        rw [mem_step_black]
        simp [draw, visits, forced hb, colours, hb]
      · rw [mem_step_black_of_ne (Ne.symm hz)]
        simp [draw, visits, forced hb, hz]
    exact ⟨fun h => (rest h.1).mpr h.2, fun h => ⟨first h, (rest (first h)).mp h⟩⟩

private theorem after_visits (s : State) (w : List Bool) (hw : follow s w) (z : Square) :
    z ∈ (step^[w.length] s).black ↔
      finish (z ∈ s.black) (visits (draw s.pos s.heading w) z) := by
  induction w generalizing s with
  | nil => simp [draw, visits, finish]
  | cons b w ih =>
    rw [follow] at hw
    rw [List.length_cons, Function.iterate_succ_apply, ih (step s) hw.2]
    by_cases hz : s.pos = z
    · subst z
      rw [mem_step_black]
      simp [draw, visits, forced hw.1, finish]
    · rw [mem_step_black_of_ne (Ne.symm hz)]
      simp [draw, visits, forced hw.1, hz]

private theorem finish_congr (w : List Bool) (a b : Prop) :
    (finish a w ↔ finish b w) ↔ (a ↔ b) := by
  induction w generalizing a b with
  | nil => rfl
  | cons x w ih =>
    rw [finish, finish, ih]
    exact not_iff_not

/-! ### Position and heading after a prescribed list of turns -/

/-- The pose at the end of a proposed list of turns, used by the certificate check.
Begin with `Spiral.not_eventuallyPeriodic` for the soundness statement. -/
def arrive (p : Square) (h : ZMod 4) : List Bool → Square × ZMod 4
  | [] => (p, h)
  | b :: w =>
    let k := nextHeading h b
    arrive (p + unit k) k w

private theorem after_follow (s : State) (w : List Bool) (hw : follow s w) :
    ((step^[w.length] s).pos, (step^[w.length] s).heading) = arrive s.pos s.heading w := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    rw [follow] at hw
    rw [List.length_cons, Function.iterate_succ_apply, ih (step s) hw.2]
    simp only [arrive, forced hw.1, step_pos, step_heading]

private theorem arrive_append (p : Square) (h : ZMod 4) (u v : List Bool) :
    arrive p h (u ++ v) = arrive (arrive p h u).1 (arrive p h u).2 v := by
  induction u generalizing p h with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, arrive, ih]

private theorem draw_append (p : Square) (h : ZMod 4) (u v : List Bool) :
    draw p h (u ++ v) = draw p h u ++ draw (arrive p h u).1 (arrive p h u).2 v := by
  induction u generalizing p h with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, draw, arrive, ih]

private theorem add_arrive (a p : Square) (h : ZMod 4) (w : List Bool) :
    arrive (a + p) h w = (a + (arrive p h w).1, (arrive p h w).2) := by
  induction w generalizing p h with
  | nil => rfl
  | cons b w ih => simp only [arrive, add_assoc, ih]

private theorem add_draw (a p : Square) (h : ZMod 4) (w : List Bool) :
    draw (a + p) h w = (draw p h w).map fun e => (a + e.1, e.2) := by
  induction w generalizing p h with
  | nil => rfl
  | cons b w ih => simp only [draw, List.map_cons, add_assoc, ih]

/-! ### A first wall that breaks every proposed period -/

private theorem after_prefix {s : State} (u v : List Bool) (h : follow s (u ++ v)) :
    follow (step^[u.length] s) v := by
  induction u generalizing s with
  | nil => exact h
  | cons b u ih =>
    rw [List.cons_append, follow] at h
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih h.2

private theorem agree_prefix {s t : State} (u v : List Bool) {w z : List Bool}
    (hu : follow s (u ++ w)) (hv : follow t (v ++ z)) (hlen : u.length ≤ v.length)
    (hs : ∀ i, ReadsBlack s i ↔ ReadsBlack t i) : v.take u.length = u := by
  induction u generalizing v s t with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp at hlen
    | cons b v =>
      rw [List.cons_append, follow] at hu hv
      have h0 := hs 0
      rw [readsBlack_zero, readsBlack_zero] at h0
      have hab : a = b := by
        have he := hu.1.trans (h0.trans hv.1.symm)
        cases a <;> cases b <;> simp at he ⊢
      have ht : ∀ i, ReadsBlack (step s) i ↔ ReadsBlack (step t) i := by
        intro i
        rw [← readsBlack_succ, ← readsBlack_succ]
        exact hs (i + 1)
      change b :: v.take u.length = a :: u
      rw [hab, ih (v := v) (s := step s) (t := step t) hu.2 hv.2 (by simpa using hlen) ht]

private theorem split_copies (w : List Bool) (a b : ℕ) :
    copiesOf w (a + b) = copiesOf w a ++ copiesOf w b := by
  induction a with
  | zero => simp [copies_zero]
  | succ a ih => rw [Nat.succ_add, copies_succ, copies_succ, ih, List.append_assoc]

private theorem length_copies (w : List Bool) (p : ℕ) :
    (copiesOf w p).length = w.length * p := by
  induction p with
  | zero => simp [copies_zero]
  | succ p ih => simp [copies_succ, ih, Nat.mul_succ, Nat.add_comm]

private theorem growing (l : Leg) (ls : List Leg) (s : State) (hg : 0 < l.growth)
    (hw : wall.length ≤ l.joint.length) (hj : l.joint.take wall.length ≠ wall)
    (hall : ∀ m : ℕ, ∃ t ≥ m, follow (step^[t] s)
      (piece l m ++ ls.flatMap fun r => piece r m)) : ¬ EventuallyPeriodic s := by
  rintro ⟨p, hp, he⟩
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp he
  have repeats (n : ℕ) (hn : T ≤ n) (k : ℕ) :
      ReadsBlack s n ↔ ReadsBlack s (n + k * p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ih.trans (hT (n + k * p) (by omega)).symm
  let m := max T p
  obtain ⟨t, hmt, hf⟩ := hall m
  have hTt : T ≤ t := le_trans (le_max_left T p) hmt
  have hp' : p ≤ l.copies + l.growth * m := calc
    p ≤ m := le_max_right T p
    _ = 1 * m := (Nat.one_mul _).symm
    _ ≤ l.growth * m := Nat.mul_le_mul_right _ hg
    _ ≤ _ := Nat.le_add_left _ _
  let d := l.copies + l.growth * m - p
  have hd : l.copies + l.growth * m = d + p := (Nat.sub_add_cancel hp').symm
  let u := ls.flatMap fun r => piece r m
  change follow (step^[t] s)
    ((copiesOf wall (l.copies + l.growth * m) ++ l.joint) ++ u) at hf
  rw [hd, split_copies] at hf
  simp only [List.append_assoc] at hf
  have hwalls := after_prefix (copiesOf wall d) (copiesOf wall p ++ (l.joint ++ u)) hf
  rw [← Function.iterate_add_apply] at hwalls
  let a := (copiesOf wall d).length + t
  change follow (step^[a] s) (copiesOf wall p ++ (l.joint ++ u)) at hwalls
  have htail := after_prefix (copiesOf wall p) (l.joint ++ u) hwalls
  have ha : T ≤ a := le_trans hTt (Nat.le_add_left _ _)
  have heq (i : ℕ) : ReadsBlack (step^[a] s) i ↔
      ReadsBlack (step^[(copiesOf wall p).length] (step^[a] s)) i := by
    simp only [readsBlack_iterate, length_copies]
    rw [add_right_comm i (wall.length * p) a]
    exact repeats (i + a) (by omega) wall.length
  cases p with
  | zero => exact (Nat.lt_irrefl 0) hp
  | succ p =>
    rw [copies_succ, List.append_assoc] at hwalls
    exact hj (agree_prefix wall l.joint hwalls htail hw heq)

/-! ### Repetition of the wall -/

/-- Position after `n` copies of displacement `d` from `p`, used to check a spiral.
See `Spiral.not_eventuallyPeriodic` for the theorem. -/
def slides (p d : Square) (n : ℕ) : Square :=
  (p.1 + (n : ℤ) * d.1, p.2 + (n : ℤ) * d.2)

private theorem slides_zero (p d : Square) : slides p d 0 = p := by
  simp [slides]

private theorem slides_succ (p d : Square) (n : ℕ) :
    slides p d (n + 1) = slides (p + d) d n := by
  ext <;> simp [slides, Int.add_mul, add_assoc, add_comm]

private theorem along_visit (p v d : Square) (a k m : ℕ) (z : Square)
    (hv : v.1 % 4 = 0 ∧ v.2 % 4 = 0)
    (hd : d = (4, 0) ∨ d = (-4, 0) ∨ d = (0, 4) ∨ d = (0, -4) ∨ d = (0, 0)) :
    (Fold.Track.along p v d a k).contains m z = true ↔
      ∃ i ≤ a + k * m, z = slides (slides p v m) d i :=
  Fold.Track.contains_along p v d a k m z hv hd

/-! ### Projecting a double lap on one square -/

open scoped Classical in
private noncomputable def ink (t : Reads) (hits : Square → Prop) : List Bool :=
  t.filterMap fun e => if hits e.1 then some e.2 else none

private theorem ink_congr (t : Reads) (a b : Square → Prop) (h : ∀ e ∈ t, a e.1 ↔ b e.1) :
    ink t a = ink t b := by
  unfold ink
  apply List.filterMap_congr rfl
  intro e he
  by_cases ha : a e.1
  · simp [ha, (h e he).mp ha]
  · simp [ha, mt (h e he).mpr ha]

private theorem ink_empty (t : Reads) (a : Square → Prop) (h : ∀ e ∈ t, ¬ a e.1) :
    ink t a = [] := by
  rw [ink_congr t a (fun _ => False) (by intro e he; exact iff_false_intro (h e he))]
  clear h
  induction t with
  | nil => rfl
  | cons e l ih =>
    simp only [ink, List.filterMap_cons, ↓reduceIte] at ih ⊢
    exact ih

private theorem draw_ink (p : Square) (h : ZMod 4) (w : List Bool) (z : Square) :
    visits (draw p h w) z = ink (draw 0 h w) (fun u => z = p + u) := by
  have he := add_draw p 0 h w
  rw [add_zero] at he
  rw [he]
  simp only [visits, ink, List.filterMap_map, Function.comp_def]
  apply List.filterMap_congr rfl
  intro e _
  simp [eq_comm]

private def hit (p d u z : Square) (n : ℕ) : Prop :=
  ∃ i < n, z = slides (p + u) d i

private theorem hit_succ (p d u z : Square) (n : ℕ) :
    hit p d u z (n + 1) ↔ z = p + u ∨ hit (p + d) d u z n := by
  constructor
  · rintro ⟨i, hi, he⟩
    cases i with
    | zero => exact Or.inl (he.trans (slides_zero _ _))
    | succ i =>
      rw [slides_succ, add_right_comm p u d] at he
      exact Or.inr ⟨i, by omega, he⟩
  · rintro (he | ⟨i, hi, he⟩)
    · exact ⟨0, by omega, he.trans (slides_zero _ _).symm⟩
    · exact ⟨i + 1, by omega, by rw [slides_succ, add_right_comm p u d]; exact he⟩

private def axisStep (d : Square) : Prop :=
  d = (4, 0) ∨ d = (-4, 0) ∨ d = (0, 4) ∨ d = (0, -4)

private def depth (d z : Square) : ℤ :=
  if d.1 = 4 then z.1 else if d.1 = -4 then -z.1 else if d.2 = 4 then z.2 else -z.2

private theorem depth_add {d : Square} (hd : axisStep d) (p u : Square) :
    depth d (p + u) = depth d p + depth d u := by
  rcases hd with rfl | rfl | rfl | rfl <;> simp [depth, add_comm]

private theorem depth_shift {d : Square} (hd : axisStep d) (p : Square) (i : ℕ) :
    depth d (slides p d i) = depth d p + 4 * (i : ℤ) := by
  rcases hd with rfl | rfl | rfl | rfl <;> simp [depth, slides, Int.mul_comm] <;> omega

private theorem next_hit_depth {d p u z : Square} {n : ℕ}
    (hd : axisStep d) (hh : hit (p + d) d u z n) :
    depth d p + depth d u + 4 ≤ depth d z := by
  obtain ⟨i, _, rfl⟩ := hh
  rw [add_right_comm p d u, ← slides_succ]
  rw [depth_shift hd, depth_add hd]
  omega

private noncomputable def layer (t : Reads) (d p z : Square) (n : ℕ) (front : Bool) : List Bool :=
  ink t fun u => (decide (3 ≤ depth d u) = front) ∧ hit p d u z n

private theorem layer_step (t : Reads) {d : Square} (hd : axisStep d)
    (ht : ∀ e ∈ t, -1 ≤ depth d e.1 ∧ depth d e.1 ≤ 4)
    (p z : Square) (n : ℕ) :
    ink t (fun u => z = p + u) ++
      (layer t d (p + d) z n true ++ layer t d (p + d) z n false) =
    layer t d p z (n + 1) true ++ layer t d p z (n + 1) false := by
  by_cases h : depth d z < depth d p + 3
  · have noHit (e) (he : e ∈ t) : ¬hit (p + d) d e.1 z n := by
      intro hx
      have := next_hit_depth hd hx
      have := ht e he
      omega
    have low (u : Square) (hu : z = p + u) : depth d u < 3 := by
      rw [hu, depth_add hd] at h
      omega
    have hnone (a : Bool) : layer t d (p + d) z n a = [] :=
      ink_empty _ _ (by intro e he hx; exact noHit e he hx.2)
    have hfront : layer t d p z (n + 1) true = [] := by
      apply ink_empty
      rintro e he ⟨hl, hh⟩
      rcases (hit_succ _ _ _ _ _).mp hh with hx | hx
      · exact not_le.mpr (low _ hx) (of_decide_eq_true hl)
      · exact noHit e he hx
    rw [hnone, hnone, hfront, List.nil_append, List.append_nil, List.nil_append]
    apply ink_congr
    intro e he
    rw [hit_succ, or_iff_left (noHit e he)]
    exact ⟨fun hm => ⟨decide_eq_false (not_le.mpr (low _ hm)), hm⟩, And.right⟩
  · have front (u : Square) (hu : z = p + u) : 3 ≤ depth d u := by
      rw [hu, depth_add hd] at h
      omega
    have trail : layer t d p z (n + 1) false = layer t d (p + d) z n false := by
      apply ink_congr
      intro e _
      rw [hit_succ]
      exact and_congr_right fun hfalse => or_iff_right fun he =>
        Bool.false_ne_true (hfalse.symm.trans (decide_eq_true (front _ he)))
    rw [trail, ← List.append_assoc]
    congr 1
    by_cases hw : depth d z < depth d p + 7
    · have noHit (u : Square) (hu : decide (3 ≤ depth d u) = true) :
          ¬hit (p + d) d u z n := by
        intro hx
        have := next_hit_depth hd hx
        have := of_decide_eq_true hu
        omega
      rw [show layer t d (p + d) z n true = [] from
        ink_empty _ _ (by intro e _ hx; exact noHit e.1 hx.1 hx.2), List.append_nil]
      apply ink_congr
      intro e _
      rw [hit_succ]
      exact ⟨fun hm => ⟨decide_eq_true (front _ hm), Or.inl hm⟩,
        fun hm => hm.2.resolve_right (noHit _ hm.1)⟩
    · have far (e) (he : e ∈ t) : z ≠ p + e.1 := by
        intro hz
        rw [hz, depth_add hd] at hw
        have := ht e he
        omega
      rw [ink_empty _ _ far, List.nil_append]
      apply ink_congr
      intro e he
      rw [hit_succ, or_iff_right (far e he)]

private def drift (h : ZMod 4) : Square := (arrive 0 h wall).1

-- The only numerical fact required about the wall. It is independent of the certificate.
private theorem wall_shape (h : ZMod 4) :
    (arrive 0 h wall).2 = h ∧ axisStep (drift h) ∧
    ∀ e ∈ draw 0 h wall, -1 ≤ depth (drift h) e.1 ∧ depth (drift h) e.1 ≤ 4 := by
  have hh : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by
    have := h.val_lt
    rw [show h = (h.val : ZMod 4) from (ZMod.natCast_zmod_val h).symm]
    have hc : h.val = 0 ∨ h.val = 1 ∨ h.val = 2 ∨ h.val = 3 := by omega
    rcases hc with h0 | h1 | h2 | h3 <;> simp [*]
  rcases hh with rfl | rfl | rfl | rfl <;>
    unfold axisStep <;> decide +kernel

private theorem arrive_wall (p : Square) (h : ZMod 4) : arrive p h wall = (p + drift h, h) := by
  have he := add_arrive p 0 h wall
  rw [add_zero, (wall_shape h).1] at he
  exact he

private theorem arrive_wall_copies (p : Square) (h : ZMod 4) (n : ℕ) :
    arrive p h (copiesOf wall n) = (slides p (drift h) n, h) := by
  induction n generalizing p with
  | zero => rw [copies_zero, arrive, slides_zero]
  | succ n ih =>
    rw [copies_succ, arrive_append, arrive_wall, slides_succ]
    exact ih _

private theorem visits_wall_copies (p : Square) (h : ZMod 4) (n : ℕ) (z : Square) :
    visits (draw p h (copiesOf wall n)) z =
      layer (draw 0 h wall) (drift h) p z n true ++
      layer (draw 0 h wall) (drift h) p z n false := by
  induction n generalizing p with
  | zero =>
    have he (a : Bool) : layer (draw 0 h wall) (drift h) p z 0 a = [] := by
      apply ink_empty
      rintro e _ ⟨_, i, hi, _⟩
      exact Nat.not_lt_zero i hi
    rw [he, he, copies_zero, draw]
    rfl
  | succ n ih =>
    rw [copies_succ, draw_append, arrive_wall, visits_append, draw_ink]
    simp only [ih]
    exact layer_step _ (wall_shape h).2.1 (wall_shape h).2.2 _ _ _

private theorem slides_add (p v u : Square) (m : ℕ) :
    slides (p + u) v m = slides p v m + u := by
  ext <;> simp [slides, add_right_comm]

private theorem slides_linear (p v d : Square) (a k m : ℕ) :
    slides (slides p v m) d (a + k * m) = slides (slides p d a) (slides v d k) m := by
  ext <;>
    simp [slides, Int.add_mul, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (m : ℤ) (k : ℤ),
      add_assoc, add_left_comm]

private theorem fold_hit (f : Fold) (p v d u : Square) (a k m : ℕ) (z : Square)
    (hv : v.1 % 4 = 0 ∧ v.2 % 4 = 0) (hd : axisStep d)
    (hc : (Fold.Track.along (p + u) v d a k).check f = true) :
    hit (slides p v (m + 1)) d u z (a + k * (m + 1) + 1) ↔
      hit (slides p v m) d u (f.apply z) (a + k * m + 1) := by
  have hd' : d = (4, 0) ∨ d = (-4, 0) ∨ d = (0, 4) ∨ d = (0, -4) ∨ d = (0, 0) := by
    rcases hd with h | h | h | h <;> simp [h]
  have he := Bool.eq_iff_iff.mp (Fold.Track.contains_succ hc m z)
  rw [along_visit _ _ _ _ _ _ _ hv hd', along_visit _ _ _ _ _ _ _ hv hd'] at he
  simpa only [hit, slides_add, Nat.lt_succ_iff] using he

private theorem fold_joint (f : Fold) (p v u : Square) (m : ℕ) (z : Square)
    (hv : v.1 % 4 = 0 ∧ v.2 % 4 = 0)
    (hc : (Fold.Track.along (p + u) v (0, 0) 0 0).check f = true) :
    z = slides p v (m + 1) + u ↔ f.apply z = slides p v m + u := by
  have hd : (0, 0) = ((4, 0) : Square) ∨ (0, 0) = ((-4, 0) : Square) ∨
      (0, 0) = ((0, 4) : Square) ∨ (0, 0) = ((0, -4) : Square) ∨ (0, 0) = ((0, 0) : Square) :=
    Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have he := Bool.eq_iff_iff.mp (Fold.Track.contains_succ hc m z)
  rw [along_visit _ _ _ _ _ _ _ hv hd, along_visit _ _ _ _ _ _ _ hv hd] at he
  simpa [slides_add, slides_zero] using he

/-! ### Reconstructing the ordered reads of one whole wall -/

private theorem fold_wall (f : Fold) (p v : Square) (h : ZMod 4) (a k m : ℕ) (z : Square)
    (hv : v.1 % 4 = 0 ∧ v.2 % 4 = 0)
    (hc : ∀ e ∈ draw 0 h wall, (Fold.Track.along (p + e.1) v (drift h) a k).check f = true) :
    visits (draw (slides p v (m + 1)) h (copiesOf wall (a + k * (m + 1) + 1))) z =
      visits (draw (slides p v m) h (copiesOf wall (a + k * m + 1))) (f.apply z) := by
  have he (front : Bool) :
      layer (draw 0 h wall) (drift h) (slides p v (m + 1)) z (a + k * (m + 1) + 1) front =
        layer (draw 0 h wall) (drift h) (slides p v m) (f.apply z) (a + k * m + 1) front := by
    apply ink_congr
    intro e ht
    exact and_congr_right fun _ => fold_hit f p v _ _ a k m z hv (wall_shape h).2.1 (hc e ht)
  rw [visits_wall_copies, visits_wall_copies, he, he]

private theorem fold_turns (f : Fold) (p v : Square) (h : ZMod 4) (w : List Bool) (m : ℕ)
    (z : Square) (hv : v.1 % 4 = 0 ∧ v.2 % 4 = 0)
    (hc : ∀ e ∈ draw 0 h w, (Fold.Track.along (p + e.1) v (0, 0) 0 0).check f = true) :
    visits (draw (slides p v (m + 1)) h w) z =
      visits (draw (slides p v m) h w) (f.apply z) := by
  rw [draw_ink, draw_ink]
  apply ink_congr
  intro e he
  exact fold_joint f p v _ m z hv (hc _ he)

/-! ### A chain of walls with affine motion at the joints -/

/-- Verify the velocities and the tracks of every read in the proposed spiral.
An empty list passes here. The first-leg test and closure at the starting pose are
checked independently. For the full certificate see `Spiral.not_eventuallyPeriodic`. -/
def geometry (f : Fold) (p v : Square) (h : ZMod 4) : List Leg → Bool
  | [] => true
  | l :: ls =>
    let d := (arrive 0 h wall).1
    let q := slides p d l.copies
    let u := slides v d l.growth
    let t := arrive q h l.joint
    decide (0 < l.copies ∧ v.1 % 4 = 0 ∧ v.2 % 4 = 0 ∧ u.1 % 4 = 0 ∧ u.2 % 4 = 0) &&
    ((draw 0 h wall).all fun e =>
      (Fold.Track.along (p + e.1) v d (l.copies - 1) l.growth).check f) &&
    ((draw 0 h l.joint).all fun e => (Fold.Track.along (q + e.1) u (0, 0) 0 0).check f) &&
    geometry f t.1 u t.2 ls

private theorem geometry_sound (f : Fold) (p v : Square) (h : ZMod 4) (ls : List Leg)
    (hc : geometry f p v h ls = true) :
    (∃ (q u : Square) (g : ZMod 4), ∀ m : ℕ,
      arrive (slides p v m) h (ls.flatMap fun l => piece l m) = (slides q u m, g)) ∧
    ∀ (m : ℕ) (z : Square),
      visits (draw (slides p v (m + 1)) h (ls.flatMap fun l => piece l (m + 1))) z =
        visits (draw (slides p v m) h (ls.flatMap fun l => piece l m)) (f.apply z) := by
  induction ls generalizing p v h with
  | nil => exact ⟨⟨p, v, h, fun _ => rfl⟩, fun _ _ => rfl⟩
  | cons l ls ih =>
    let d := drift h
    let q := slides p d l.copies
    let u := slides v d l.growth
    let t := arrive q h l.joint
    rw [geometry] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨hp, vx, vy, ux, uy⟩, hw⟩, hj⟩, ht⟩ := hc
    obtain ⟨he, hz⟩ := ih t.1 u t.2 ht
    let n := fun m => l.copies + l.growth * m
    have hq (m : ℕ) : slides (slides p v m) (drift h) (n m) = slides q u m :=
      slides_linear p v d l.copies l.growth m
    have ho (m : ℕ) : arrive (slides q u m) h l.joint = (slides t.1 u m, t.2) := by
      have ha := add_arrive (slides 0 u m) q h l.joint
      simpa only [← slides_add, zero_add] using ha
    have wraps (m : ℕ) :
        arrive (slides p v m) h (piece l m) = (slides t.1 u m, t.2) := by
      change arrive _ _ (copiesOf wall (n m) ++ l.joint) = _
      rw [arrive_append, arrive_wall_copies]
      exact (congrArg (fun a => arrive a h l.joint) (hq m)).trans (ho m)
    have reads (m : ℕ) (z : Square) :
        visits (draw (slides p v m) h (piece l m)) z =
          visits (draw (slides p v m) h (copiesOf wall (n m))) z ++
          visits (draw (slides q u m) h l.joint) z := by
      change visits (draw _ _ (copiesOf wall (n m) ++ l.joint)) z = _
      rw [draw_append, arrive_wall_copies, visits_append]
      simp only [hq]
    constructor
    · obtain ⟨r, b, j, he⟩ := he
      refine ⟨r, b, j, fun m => ?_⟩
      rw [List.flatMap_cons, arrive_append, wraps]
      exact he m
    · intro m z
      have count (i : ℕ) : n i = l.copies - 1 + l.growth * i + 1 := by
        unfold n
        omega
      rw [List.flatMap_cons, List.flatMap_cons, draw_append, draw_append,
        wraps, wraps, visits_append, visits_append, reads, reads, count, count m]
      rw [fold_wall _ _ _ _ _ _ _ _ ⟨vx, vy⟩ hw,
        fold_turns f q u h l.joint m z ⟨ux, uy⟩ hj]
      exact congrArg (fun w => _ ++ w) (hz m z)

/-! ### Propagating the discrepancies between two finite boards -/

/-- Follow the folding orbit until it reaches a fixed square. The certificate
rejects if it reads a marked square, or if it runs out of fuel.
See `Spiral.not_eventuallyPeriodic` for the whole argument. -/
def avoids (f : Fold) (seen : Board) : ℕ → Square → Bool
  | 0, _ => false
  | fuel + 1, z => !seen.mem z && (f.apply z == z || avoids f seen fuel (f.apply z))

/-- The ant can initially disagree with the folded board only off all subsequent
read positions. Test both supports, taking up to nine possible preimages per square.
This is the colour test in the certificate of `Spiral.not_eventuallyPeriodic`. -/
def compatible (f : Fold) (seen x y : Board) : Bool :=
  let test := fun z => (x.mem (f.apply z) == y.mem z) || avoids f seen 64 (f.apply z)
  let shifts := fun a : ℤ => [a - 4, a, a + 4]
  y.toList.all test && x.toList.all fun u =>
    (shifts u.1).all fun i => (shifts u.2).all fun j => test (i, j)

private theorem avoids_sound (f : Fold) (seen : Board) (n : ℕ) (z : Square)
    (ha : avoids f seen n z = true) (j : ℕ) : f.apply^[j] z ∉ seen.toSet := by
  induction n generalizing z j with
  | zero => simp [avoids] at ha
  | succ n ih =>
    simp only [avoids, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at ha
    cases j with
    | zero => exact fun h => Bool.false_ne_true (ha.1.symm.trans h)
    | succ j =>
      rw [Function.iterate_succ_apply]
      rcases ha.2 with he | he
      · rw [he, Function.iterate_fixed he]
        exact fun h => Bool.false_ne_true (ha.1.symm.trans h)
      · exact ih _ he _

private theorem axis_near (lo hi a : ℤ) :
    a ∈ [Fold.axis lo hi a - 4, Fold.axis lo hi a, Fold.axis lo hi a + 4] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Fold.axis]
  split <;> omega

private theorem compatible_sound (f : Fold) (seen x y : Board) (hc : compatible f seen x y = true)
    (z : Square) (he : ¬ (z ∈ y.toSet ↔ f.apply z ∈ x.toSet)) :
    ∀ j : ℕ, f.apply^[j + 1] z ∉ seen.toSet := by
  let test := fun u => (x.mem (f.apply u) == y.mem u) || avoids f seen 64 (f.apply u)
  have ht : test z = true := by
    rw [compatible, Bool.and_eq_true] at hc
    obtain ⟨hl, hr⟩ := hc
    by_cases hz : z ∈ y.toSet
    · exact List.all_eq_true.mp hl z (Board.mem_toList.mpr hz)
    · have hx : f.apply z ∈ x.toSet := by
        by_contra hn
        exact he (iff_of_false hz hn)
      have hh := List.all_eq_true.mp hr (f.apply z) (Board.mem_toList.mpr hx)
      have hh' := List.all_eq_true.mp hh z.1 (axis_near _ _ z.1)
      exact List.all_eq_true.mp hh' z.2 (axis_near _ _ z.2)
  have ha : avoids f seen 64 (f.apply z) = true := by
    unfold test at ht
    rw [Bool.or_eq_true] at ht
    apply ht.resolve_left
    intro heq
    exact he (Bool.eq_iff_iff.mp (beq_iff_eq.mp heq).symm)
  exact fun j => avoids_sound f seen 64 _ ha j

/-- Compare the reads in a proposed lap to a computation from the finite board.
The correctness theorem of the certificate is `Spiral.not_eventuallyPeriodic`. -/
def agrees (r : Run) : List Bool → Bool
  | [] => true
  | b :: w => (b == r.read) && agrees r.step w

private theorem agrees_iff (r : Run) (w : List Bool) :
    agrees r w = true ↔ follow r.state w := by
  induction w generalizing r with
  | nil => simp [agrees, follow]
  | cons b w ih =>
    rw [agrees, Bool.and_eq_true, beq_iff_eq, ih, Run.state_step, follow]
    rw [Bool.eq_iff_iff, Run.read_iff]
    rfl

/-- Check the four parts of the certificate at the proposed entry to lap zero.

* `agrees` compares the whole first word to the actual lap from `r`.
* `geometry` checks each letter's track and both endpoint velocities. The end poses of
  laps zero and one enforce a constant displacement and return of the heading on all laps.
* `compatible` follows each colour discrepancy under the fold, rejecting any orbit
  that touches a read of lap zero or that fails to reach a fixed square in time.
* The first wall must grow. Its joint must start with 32 reads different as a word
  from the wall, so a period cannot extend over this joint on all long laps.

The combined implication is `Spiral.not_eventuallyPeriodic`. -/
def checkFrom (c : Spiral) (r : Run) : Bool :=
  let w := c.lap 0
  let t := arrive r.pos r.heading w
  let v := t.1 - r.pos
  let seen := Board.ofList ((draw r.pos r.heading w).map Prod.fst)
  let growth := match c.legs with
    | [] => false
    | l :: _ => decide (0 < l.growth ∧ wall.length ≤ l.joint.length ∧
        l.joint.take wall.length ≠ wall)
  growth && (c.fold.valid && (geometry c.fold r.pos v r.heading c.legs &&
    (decide (t = (r.pos + v, r.heading) ∧
      arrive (r.pos + v) r.heading (c.lap 1) = (r.pos + v + v, r.heading)) &&
    (agrees r w && compatible c.fold seen r.black (r.walk w.length).black))))

/-- Verify a fold certificate on an explicit list of black squares. Repeated entries
are harmless. See `Spiral.not_eventuallyPeriodic` for the implication of success. -/
def check (c : Spiral) (xs : List Square) : Bool :=
  c.checkFrom ((Run.start xs).walk c.onset)

private theorem slides_one (p v : Square) : slides p v 1 = p + v := by
  rw [slides_succ, slides_zero]

private theorem lap_closure (c : Spiral) (p v : Square) (h : ZMod 4)
    (hg : geometry c.fold p v h c.legs = true)
    (h0 : arrive p h (c.lap 0) = (p + v, h))
    (h1 : arrive (p + v) h (c.lap 1) = (p + v + v, h)) :
    ∀ m : ℕ, arrive (slides p v m) h (c.lap m) = (slides p v (m + 1), h) := by
  obtain ⟨⟨q, u, g, ha⟩, _⟩ := geometry_sound _ _ _ _ _ hg
  have he (m : ℕ) : arrive (slides p v m) h (c.lap m) = (slides q u m, g) := ha m
  have hz := he 0
  have ho := he 1
  rw [slides_zero, slides_zero, h0, Prod.mk.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  rw [slides_one, slides_one, h1, Prod.mk.injEq] at ho
  have hu : v = u := add_left_cancel ho.1
  subst u
  intro m
  rw [he, slides_succ]

private theorem ink_seen (p : Square) (h : ZMod 4) (w : List Bool) (z : Square)
    (hz : z ∉ (Board.ofList ((draw p h w).map Prod.fst)).toSet) :
    visits (draw p h w) z = [] := by
  simp only [Board.toSet_ofList, Set.mem_ofPred_eq, List.mem_map, not_exists,
    not_and] at hz
  apply List.filterMap_eq_nil_iff.mpr
  intro e he
  simp [hz e he]

/-! ### Following all laps, with the same discrepancy set -/

-- The visit history at a square. Each entry is from a prescribed turn at that square,
-- before any colour check. In particular it need not be a legal history.
private def logAt (c : Spiral) (p v : Square) (h : ZMod 4) (m : ℕ) (z : Square) : List Bool :=
  visits (draw (slides p v m) h (c.lap m)) z

private theorem to_initial (c : Spiral) (p v : Square) (h : ZMod 4)
    (hg : geometry c.fold p v h c.legs = true) (m : ℕ) (z : Square) :
    logAt c p v h m z = logAt c p v h 0 (c.fold.apply^[m] z) := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ← ih]
    exact (geometry_sound _ _ _ _ _ hg).2 m z

private theorem all_laps (c : Spiral) (r : Run) (v : Square)
    (hg : geometry c.fold r.pos v r.heading c.legs = true)
    (h0 : arrive r.pos r.heading (c.lap 0) = (r.pos + v, r.heading))
    (h1 : arrive (r.pos + v) r.heading (c.lap 1) = (r.pos + v + v, r.heading))
    (hf : follow r.state (c.lap 0))
    (hc : compatible c.fold (Board.ofList ((draw r.pos r.heading (c.lap 0)).map Prod.fst))
      r.black (r.walk (c.lap 0).length).black = true)
    (hne : ∀ m, 0 < (c.lap m).length) (m : ℕ) :
    ∃ t ≥ m, follow (step^[t] r.state) (c.lap m) := by
  let L := logAt c r.pos v r.heading
  have he (m : ℕ) (z : Square) : L (m + 1) z = L m (c.fold.apply z) :=
    (geometry_sound _ _ _ _ _ hg).2 m z
  have ha := lap_closure c r.pos v r.heading hg h0 h1
  let S := fun n => step^[n] r.state
  let D := fun z => ¬ (z ∈ (S (c.lap 0).length).black ↔ c.fold.apply z ∈ r.state.black)
  have noVisits (z : Square) (hz : D z) (m : ℕ) : L (m + 1) z = [] := by
    rw [he]
    change logAt _ _ _ _ _ _ = []
    rw [to_initial _ _ _ _ hg]
    unfold logAt
    rw [slides_zero]
    apply ink_seen
    apply compatible_sound _ _ _ _ hc z _ m
    unfold D at hz
    unfold S at hz
    rw [← Run.state_walk] at hz
    exact hz
  have each (i : ℕ) : ∃ t ≥ i, (S t).pos = slides r.pos v i ∧
      (S t).heading = r.heading ∧ follow (S t) (c.lap i) ∧
      ∀ z, ¬ (z ∈ (step^[(c.lap i).length] (S t)).black ↔ c.fold.apply z ∈ (S t).black) →
        D z := by
    induction i with
    | zero =>
      rw [slides_zero]
      exact ⟨0, le_rfl, rfl, rfl, hf, fun _ => id⟩
    | succ i ih =>
      obtain ⟨t, hti, hp, hh, hw, hd⟩ := ih
      let a := (c.lap i).length + t
      have ta : i + 1 ≤ a := by
        have := hne i
        unfold a
        omega
      have origin : S a = step^[(c.lap i).length] (S t) := Function.iterate_add_apply _ _ _ _
      have hp' : ((S a).pos, (S a).heading) = (slides r.pos v (i + 1), r.heading) := by
        rw [origin, after_follow _ _ hw, hp, hh, ha]
      obtain ⟨px, hx⟩ := Prod.mk.inj hp'
      have law : follow (S a) (c.lap (i + 1)) := by
        apply (follows_iff _ _).mpr
        intro z
        rw [px, hx]
        change colours _ (L (i + 1) z)
        have hw' := (follows_iff _ _).mp hw (c.fold.apply z)
        rw [hp, hh] at hw'
        have hw'' : colours (c.fold.apply z ∈ (S t).black) (L (i + 1) z) := by
          rw [he]
          exact hw'
        by_cases hd' : D z
        · rw [noVisits _ hd' i]
          exact True.intro
        · have hb : z ∈ (S a).black ↔ c.fold.apply z ∈ (S t).black := by
            rw [origin]
            exact of_not_not (mt (hd z) hd')
          rwa [propext hb]
      refine ⟨a, ta, px, hx, law, fun z hn => hd z ?_⟩
      have prev := after_visits (S t) _ hw (c.fold.apply z)
      have next := after_visits (S a) _ law z
      rw [hp, hh, ← origin] at prev
      rw [px, hx] at next
      have same : (z ∈ (step^[(c.lap (i + 1)).length] (S a)).black ↔
          c.fold.apply z ∈ (S a).black) ↔
          (z ∈ (S a).black ↔ c.fold.apply z ∈ (S t).black) := by
        rw [next, prev]
        change (finish _ (L (i + 1) z) ↔ finish _ (L i (c.fold.apply z))) ↔ _
        rw [he, finish_congr]
      rw [← origin]
      exact mt same.mpr hn
  obtain ⟨t, hti, _, _, ht, _⟩ := each m
  exact ⟨t, hti, ht⟩

private theorem from_run (c : Spiral) (r : Run) (hc : c.checkFrom r = true) :
    ¬ EventuallyPeriodic r.state := by
  simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq, agrees_iff] at hc
  obtain ⟨hl, _, hg, ⟨h0, h1⟩, hf, hb⟩ := hc
  cases hs : c.legs with
  | nil => simp [hs] at hl
  | cons l ls =>
    rw [hs] at hl
    have hl' : 0 < l.growth ∧ wall.length ≤ l.joint.length ∧
        l.joint.take wall.length ≠ wall := of_decide_eq_true hl
    have hn (m : ℕ) : 0 < (c.lap m).length := by
      simp only [lap, hs, List.flatMap_cons, piece, List.length_append]
      have hwall : 0 < wall.length := by decide
      have := hl'.2.1
      omega
    apply growing l ls r.state hl'.1 hl'.2.1 hl'.2.2
    intro m
    obtain ⟨t, ht, hw⟩ := all_laps c r _ hg h0 h1 hf hb hn m
    refine ⟨t, ht, ?_⟩
    rw [lap, hs, List.flatMap_cons] at hw
    exact hw

/-- A fold certificate proves that the true turn sequence from the named squares
does not agree with any periodic sequence on a tail. This covers all positive
periods. The check need only read the input and perform finite computations. -/
theorem not_eventuallyPeriodic (c : Spiral) (xs : List Square) (hc : c.check xs = true) :
    ¬ EventuallyPeriodic (start {z | z ∈ xs}) := by
  have he := from_run c ((Run.start xs).walk c.onset) hc
  rw [Run.state_walk, Run.state_start, eventuallyPeriodic_iterate] at he
  exact he

/-- Use a checked certificate with a finite set of starting squares.
Converting the input list discards any duplicates and preserves every colour. -/
theorem not_eventuallyPeriodic_toFinset (c : Spiral) (xs : List Square)
    (hc : c.check xs = true) : ¬ EventuallyPeriodic (start (↑xs.toFinset : Set Square)) := by
  rw [List.coe_toFinset]
  exact not_eventuallyPeriodic c xs hc

end Spiral

end LangtonAnt
