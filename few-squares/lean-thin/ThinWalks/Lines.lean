module

public import ThinWalks.Defs
public import ThinWalks.Visits
public import ThinWalks.Removal
public import ThinWalks.Pumping
import ThinWalks.Walk

/-!
# The lines of a thin walk

All but a few lines of an axis are crossed only a few times, with few different marks. So two lines
with the same list can be found, with only such lines between them.
-/

public section

namespace ThinWalks.Lines

open CutProof Removal Pumping Walk Visits

/-! ## Counting steps by their squares -/

theorem count_or {α : Type} (P Q R : α → Bool) (h : ∀ x, R x = (P x || Q x)) (l : List α) :
    (l.filter R).length ≤ (l.filter P).length + (l.filter Q).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    have := h x
    cases hp : P x <;> cases hq : Q x <;> rw [hp, hq] at this <;> simp [hp, hq, this] <;> omega

theorem count_list (f : Nat → Int × Int) (c : Nat) (l : List Nat) : ∀ L : List (Int × Int),
    (∀ z ∈ L, (l.filter fun n => decide (f n = z)).length ≤ c) →
    (l.filter fun n => decide (f n ∈ L)).length ≤ L.length * c := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons z L ih =>
    intro h
    have a := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have b := h z List.mem_cons_self
    have := count_or (fun n => decide (f n = z)) (fun n => decide (f n ∈ L)) (fun n => decide (f n ∈ z :: L))
      (fun n => by rw [Bool.eq_iff_iff]; simp) l
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- The two values of the square before step `n`. -/
@[expose] def pair (a : World) (u : Axis) (n : Nat) : Int × Int :=
  (u.value (run n a).pos, u.other.value (run n a).pos)

theorem count_pairs (a : World) (u : Axis) (t c : Nat) (P : Nat → Prop) [DecidablePred P] (L : List (Int × Int))
    (sub : ∀ n, n < t → P n → pair a u n ∈ L)
    (each : ∀ z, (u.value z, u.other.value z) ∈ L → visits a z t ≤ c) :
    ((List.range t).filter fun n => decide (P n)).length ≤ L.length * c := by
  refine Nat.le_trans (count_mono _ (fun n => decide (pair a u n ∈ L)) _ fun n hn h =>
    decide_eq_true (sub n (List.mem_range.mp hn) (of_decide_eq_true h))) ?_
  refine count_list (pair a u) c _ L fun y hy => ?_
  by_cases some : ∃ n, n < t ∧ pair a u n = y
  · obtain ⟨n, _, rfl⟩ := some
    refine Nat.le_trans (count_mono _ (fun m => decide ((run m a).pos = (run n a).pos)) _ fun m _ h => ?_)
      (each _ hy)
    have h := of_decide_eq_true h
    exact decide_eq_true (same_square u (congrArg Prod.fst h) (congrArg Prod.snd h))
  · have : ((List.range t).filter fun n => decide (pair a u n = y)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro n hn h
      exact some ⟨n, List.mem_range.mp hn, of_decide_eq_true h⟩
    rw [this]
    exact Nat.zero_le _

/-! ## Regular lines -/

/-- The lines near the values in `X`. -/
@[expose] def nearLines (r : Nat) (X : List Int) : List Int :=
  X.flatMap fun x => (List.range (2 * r + 2)).map fun j : Nat => x - r + j

theorem nearLines_length {r : Nat} {X : List Int} (h : X.length ≤ r) : (nearLines r X).length ≤ odd r := by
  have := flat_length (fun x : Int => (List.range (2 * r + 2)).map fun j : Nat => x - r + j) (2 * r + 2) X
    (fun x _ => by simp)
  exact Nat.le_trans this (Nat.mul_le_mul_right _ h)

theorem regular {r : Nat} {X : List Int} {w : Int} (h : w ∉ nearLines r X) : Safe r X (w - 1) ∧ Safe r X w := by
  have key : ∀ x ∈ X, w < x - r ∨ x + r + 1 < w := by
    intro x hx
    apply Classical.byContradiction
    intro no
    refine h (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨(w - x + r).toNat, ?_, ?_⟩⟩)
    · rw [List.mem_range]; omega
    · omega
  constructor <;> intro x hx <;> have := key x hx <;> omega

theorem safe_out {r : Nat} {X : List Int} {c : Int} (h : Safe r X c) : c ∉ X := fun hc => by
  have := h c hc
  omega

/-- A step begins next to the line that it crosses. -/
theorem across_near {a : World} {u : Axis} {w : Int} {n : Nat} (h : Across a u w n) :
    u.value (run n a).pos = w - 1 ∨ u.value (run n a).pos = w := by
  unfold Across at h
  rw [pos_succ, value_plus] at h
  rcases value_unit u (run (n + 1) a).dir with d | d <;> rw [d] at h <;> omega

variable {S : List Square} {r t : Nat} {u : Axis} {X Y : List Int}

/-- The marks on regular lines. -/
@[expose] def marks (Y : List Int) : List (Fin 4 × Int) :=
  Y.flatMap fun y => [((0 : Fin 4), y), (1, y), (2, y), (3, y)]

theorem marks_length (h : Y.length ≤ r) : (marks Y).length ≤ 4 * r := by
  have := flat_length (fun y : Int => [((0 : Fin 4), y), (1, y), (2, y), (3, y)]) 4 Y (fun _ _ => Nat.le_refl _)
  unfold marks
  omega

theorem mem_marks {m : Fin 4 × Int} (h : m.2 ∈ Y) : m ∈ marks Y := by
  refine List.mem_flatMap.mpr ⟨m.2, h, ?_⟩
  obtain ⟨d, y⟩ := m
  match d with
  | 0 | 1 | 2 | 3 => simp

/-- **A regular line is crossed only a few times, with few marks.** -/
theorem regular_line (lenY : Y.length ≤ r)
    (all : ∀ z, Left (start S) t z → u.value z ∈ X ∨ u.other.value z ∈ Y) {w : Int} (h : w ∉ nearLines r X) :
    (list (start S) u w t).length ≤ often r ∧ ∀ m ∈ list (start S) u w t, m ∈ marks Y := by
  obtain ⟨s1, s2⟩ := regular h
  have side : ∀ n, n < t → Across (start S) u w n → u.other.value (run n (start S)).pos ∈ Y := by
    intro n hn c
    rcases all _ ⟨n, hn, rfl⟩ with x | y
    · rcases across_near c with e | e <;> rw [e] at x
      · exact absurd x (safe_out s1)
      · exact absurd x (safe_out s2)
    · exact y
  constructor
  · rw [list_length]
    have := count_pairs (start S) u t (few r) (fun n => Across (start S) u w n)
      (Y.flatMap fun y => [(w - 1, y), (w, y)]) (fun n hn c => by
        refine List.mem_flatMap.mpr ⟨_, side n hn c, ?_⟩
        unfold pair
        rcases across_near c with e | e <;> rw [e] <;> simp) (fun z hz => by
        obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hz
        have : Safe r X (u.value z) := by
          simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hy
          rcases hy with hy | hy
          · rw [hy.1]; exact s1
          · rw [hy.1]; exact s2
        have := visits_safe lenY all z this
        omega)
    refine Nat.le_trans this ?_
    have := flat_length (fun y : Int => [(w - 1, y), (w, y)]) 2 Y (fun _ _ => Nat.le_refl _)
    unfold often
    exact Nat.mul_le_mul_right _ (by omega)
  · intro m hm
    obtain ⟨n, hn, c, rfl⟩ := mem_list.mp hm
    exact mem_marks (side n hn c)

/-! ## Between regular lines -/

/-- The steps that begin between two values. -/
@[expose] def between (a : World) (u : Axis) (w : Int) (k t : Nat) : Nat :=
  ((List.range t).filter fun n => decide (w ≤ u.value (run n a).pos ∧ u.value (run n a).pos < w + k)).length

theorem between_le (lenY : Y.length ≤ r)
    (all : ∀ z, Left (start S) t z → u.value z ∈ X ∨ u.other.value z ∈ Y) (w : Int) (k : Nat)
    (h : ∀ l, w ≤ l → l < w + k → l ∉ nearLines r X) : between (start S) u w k t ≤ k * often r := by
  have := count_pairs (start S) u t (few r)
    (fun n => w ≤ u.value (run n (start S)).pos ∧ u.value (run n (start S)).pos < w + k)
    ((List.range k).flatMap fun j : Nat => Y.map fun y => (w + j, y)) (fun n hn c => by
      have safe := (regular (h _ c.1 c.2)).2
      refine List.mem_flatMap.mpr ⟨(u.value (run n (start S)).pos - w).toNat, by rw [List.mem_range]; omega,
        List.mem_map.mpr ⟨u.other.value (run n (start S)).pos, ?_, ?_⟩⟩
      · exact (all _ ⟨n, hn, rfl⟩).resolve_left (safe_out safe)
      · unfold pair
        exact Prod.ext (by simp only; omega) rfl) (fun z hz => by
      obtain ⟨j, hj, hy⟩ := List.mem_flatMap.mp hz
      obtain ⟨y, _, e⟩ := List.mem_map.mp hy
      have hj := List.mem_range.mp hj
      have e := congrArg Prod.fst e
      simp only at e
      have := visits_safe lenY all z (regular (h _ (by omega) (by omega))).2
      omega)
  refine Nat.le_trans this ?_
  have := flat_length (fun j : Nat => Y.map fun y => (w + j, y)) r (List.range k) (fun _ _ => by simpa using lenY)
  rw [List.length_range] at this
  refine Nat.le_trans (Nat.mul_le_mul_right _ this) ?_
  rw [Nat.mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  unfold often
  exact Nat.mul_le_mul_right _ (by omega)

/-- **Two lines with the same list, and only a few steps between them.** -/
theorem equal_lines (thin : ThinTo r (start S) t) (u : Axis) {p q : Int} (long : p + room r ≤ q) :
    ∃ (w : Int) (k : Nat), 0 < k ∧ p < w - 1 ∧ w + 2 * k < q ∧
      list (start S) u w t = list (start S) u (w + 2 * k) t ∧
      between (start S) u w (2 * k) t ≤ 2 * k * often r := by
  obtain ⟨X, Y, lenX, lenY, all⟩ := cover thin u
  have lenN := nearLines_length lenX
  obtain ⟨w, k, pos, a, b, _, _, apart, same⟩ := two_lines (fun l => list (start S) u l t) (marks Y) (often r)
    (4 * r) (marks_length lenY) p q (nearLines r X) (nearLines r X) (fun _ h => h)
    (fun l _ hl => regular_line lenY all hl) (by
      have : 2 * ((nearLines r X).length + 1) * words (often r) (4 * r) ≤
          2 * (odd r + 1) * words (often r) (4 * r) := Nat.mul_le_mul_right _ (by omega)
      unfold room at long
      omega)
  refine ⟨w, k, pos, a.1, b.2, same, between_le lenY all w (2 * k) fun l h1 h2 h3 => ?_⟩
  have := apart l h3
  omega

/-! ## The traffic of a thin walk -/

/-- **A thin walk has bounded traffic.** -/
theorem thin_traffic (thin : ThinTo r (start S) t) : Traffic S (often r) (odd r) (kinds r) t where
  heavy := by
    intro u p q _ L nd h
    obtain ⟨X, Y, lenX, lenY, all⟩ := cover thin u
    refine Nat.le_trans (nodup_le nd fun l hl => ?_) (nearLines_length lenX)
    apply Classical.byContradiction
    intro no
    have a := (regular_line lenY all no).1
    have b := (h l hl).2
    rw [list_length] at a
    omega
  light := by
    intro u p q _ L nd h
    obtain ⟨X, Y, lenX, lenY, all⟩ := cover thin u
    have sub : ∀ m ∈ L, m ∈ marks Y ++ (nearLines r X).flatMap fun l =>
        if times (start S) u l t ≤ often r then list (start S) u l t else [] := by
      intro m hm
      obtain ⟨l, n, _, few, hn, c, e⟩ := h m hm
      have mem : m ∈ list (start S) u l t := mem_list.mpr ⟨n, hn, c, e⟩
      rw [List.mem_append]
      by_cases hl : l ∈ nearLines r X
      · exact Or.inr (List.mem_flatMap.mpr ⟨l, hl, by rw [case_yes few]; exact mem⟩)
      · exact Or.inl ((regular_line lenY all hl).2 m mem)
    refine Nat.le_trans (nodup_le nd sub) ?_
    rw [List.length_append]
    have a := marks_length lenY
    have b := flat_length (fun l => if times (start S) u l t ≤ often r then list (start S) u l t else [])
      (often r) (nearLines r X) (fun l _ => by
        by_cases few : times (start S) u l t ≤ often r
        · rw [case_yes few, list_length]; exact few
        · rw [case_no few]; exact Nat.zero_le _)
    have c := Nat.mul_le_mul_right (often r) (nearLines_length lenX)
    unfold kinds
    omega

end ThinWalks.Lines
