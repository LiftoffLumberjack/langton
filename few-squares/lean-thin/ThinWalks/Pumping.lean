module

public import ThinWalks.Axes

/-!
# Counting: two equal lists in a long gap

Nothing here speaks about the ant. If only few different lists are possible, then among many lines
there are two with the same list, with a distance that is even, and with none of some protected
lines between them.
-/

public section

namespace ThinWalks.Pumping

/-! ## Lists without repetitions -/

theorem nodup_le {α : Type} [DecidableEq α] :
    ∀ {l m : List α}, l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro m _ _; exact Nat.zero_le _
  | cons x l ih =>
    intro m nd sub
    obtain ⟨new, nd⟩ := List.nodup_cons.mp nd
    have hx := sub x List.mem_cons_self
    have := ih (m := m.erase x) nd fun y hy => by
      have ne : y ≠ x := fun h => new (h ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub y (List.mem_cons_of_mem _ hy))
    rw [List.length_erase_of_mem hx] at this
    have pos : 0 < m.length := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

/-- At most `k` things with a property fit into a list of length `k`. -/
theorem atMost_list {α : Type} : ∀ {k : Nat} {P : α → Prop}, AtMost k P →
    ∃ l : List α, l.length ≤ k ∧ ∀ x, P x → x ∈ l := by
  intro k
  induction k with
  | zero =>
    intro P h
    refine ⟨[], Nat.le_refl _, fun x hx => ?_⟩
    have := h [x] (by simp) (by simpa using hx)
    simp at this
  | succ k ih =>
    intro P h
    by_cases some : ∃ x, P x
    · obtain ⟨x, hx⟩ := some
      obtain ⟨l, len, all⟩ := ih (P := fun y => P y ∧ y ≠ x) (by
        intro l nd hl
        have := h (x :: l) (List.nodup_cons.mpr ⟨fun hm => (hl x hm).2 rfl, nd⟩) (by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact (hl y hy).1)
        simpa using this)
      refine ⟨x :: l, by simpa using len, fun y hy => ?_⟩
      by_cases e : y = x
      · rw [e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (all y ⟨hy, e⟩)
    · exact ⟨[], Nat.zero_le _, fun x hx => absurd ⟨x, hx⟩ some⟩

theorem split_length {α : Type} (P : α → Bool) (l : List α) :
    (l.filter P).length + (l.filter fun x => !P x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : P x <;> simp [h] <;> omega

/-- The pigeonhole principle: more than `m` things for each of the colours. -/
theorem pigeon {α γ : Type} [DecidableEq γ] (f : α → γ) (m : Nat) :
    ∀ (colours : List γ) (l : List α), l.Nodup → (∀ x ∈ l, f x ∈ colours) →
      colours.length * m < l.length →
      ∃ l' : List α, l'.Nodup ∧ (∀ x ∈ l', x ∈ l) ∧ m < l'.length ∧
        ∀ x ∈ l', ∀ y ∈ l', f x = f y := by
  intro colours
  induction colours with
  | nil =>
    intro l _ all big
    cases l with
    | nil => simp at big
    | cons x l => exact absurd (all x List.mem_cons_self) List.not_mem_nil
  | cons g colours ih =>
    intro l nd all big
    by_cases many : m < (l.filter fun x => decide (f x = g)).length
    · refine ⟨_, nd.filter _, fun x hx => (List.mem_filter.mp hx).1, many, fun x hx y hy => ?_⟩
      rw [of_decide_eq_true (List.mem_filter.mp hx).2, of_decide_eq_true (List.mem_filter.mp hy).2]
    · have parts := split_length (fun x => decide (f x = g)) l
      rw [List.length_cons, Nat.succ_mul] at big
      obtain ⟨l', a, b, c, d⟩ := ih (l.filter fun x => !decide (f x = g)) (nd.filter _) (by
        intro x hx
        obtain ⟨hx, no⟩ := List.mem_filter.mp hx
        rcases List.mem_cons.mp (all x hx) with h | h
        · simp [h] at no
        · exact h) (by omega)
      exact ⟨l', a, fun x hx => (List.mem_filter.mp (b x hx)).1, c, d⟩

/-! ## The number of lists -/

theorem mem_lists {μ : Type} (M : List μ) : ∀ (n : Nat) (l : List μ), l.length ≤ n → (∀ m ∈ l, m ∈ M) →
    l ∈ lists M n := by
  intro n
  induction n with
  | zero =>
    intro l h _
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this, lists]
  | succ n ih =>
    intro l h sub
    cases l with
    | nil => exact List.mem_cons_self
    | cons m l =>
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨m, sub m List.mem_cons_self, ?_⟩)
      exact List.mem_map.mpr ⟨l, ih l (by simpa using h) fun y hy => sub y (List.mem_cons_of_mem _ hy), rfl⟩

theorem flat_length {α β : Type} (f : α → List β) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, (f x).length ≤ c) → (l.flatMap f).length ≤ l.length * c := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro h
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    omega

theorem words_succ (B W : Nat) : words (B + 1) W = 1 + W * words B W := by
  have move : ∀ l : List Nat, (l.map fun j => W ^ (j + 1)).sum = W * (l.map fun j => W ^ j).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Nat.mul_add, Nat.pow_succ,
        Nat.mul_comm (W ^ j)]
  unfold words
  rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, ← move]
  rfl

theorem words_pos (B W : Nat) : 0 < words B W := by
  cases B with
  | zero => simp [words]
  | succ B => rw [words_succ]; omega

theorem lists_length {μ : Type} (M : List μ) (W : Nat) (h : M.length ≤ W) :
    ∀ n, (lists M n).length ≤ words n W := by
  intro n
  induction n with
  | zero => simp [lists, words]
  | succ n ih =>
    rw [words_succ, lists, List.length_cons]
    have := flat_length (fun m => (lists M n).map (m :: ·)) (words n W) M fun m _ => by
      rw [List.length_map]; exact ih
    have := Nat.mul_le_mul_right (words n W) h
    omega

/-! ## Two lines with the same list -/

/-- How many of the protected lines are smaller than `w`. -/
def before (X : List Int) (w : Int) : Nat := (X.filter fun x => decide (x < w)).length

theorem before_le (X : List Int) (w : Int) : before X w ≤ X.length := List.length_filter_le _ _

theorem before_mono (X : List Int) {v w : Int} (h : v ≤ w) : before X v ≤ before X w := by
  unfold before
  induction X with
  | nil => exact Nat.le_refl _
  | cons x X ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem before_lt (X : List Int) {v w x : Int} (hx : x ∈ X) (h : v ≤ x) (h' : x < w) :
    before X v < before X w := by
  induction X with
  | nil => exact absurd hx List.not_mem_nil
  | cons y X ih =>
    have mono := before_mono X (show v ≤ w by omega)
    rcases List.mem_cons.mp hx with rfl | hx
    · unfold before at *
      rw [List.filter_cons_of_neg (by simp; omega), List.filter_cons_of_pos (by simpa using h'),
        List.length_cons]
      omega
    · have := ih hx
      unfold before at *
      simp only [List.filter_cons, decide_eq_true_eq]
      split <;> split <;> simp <;> omega

/-- The `n` lines after `p + 1`. -/
@[expose] def lines (p : Int) (n : Nat) : List Int := (List.range n).map fun i : Nat => p + 2 + i

theorem lines_nodup (p : Int) (n : Nat) : (lines p n).Nodup := by
  unfold lines
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp fun h e => h (by omega)

theorem two_lines {μ : Type} [DecidableEq μ] (L : Int → List μ) (M : List μ) (B W : Nat)
    (few : M.length ≤ W) (p q : Int) (bad X : List Int) (sub : ∀ x ∈ X, x ∈ bad)
    (short : ∀ w, LineIn p q w → w ∉ bad → (L w).length ≤ B ∧ ∀ m ∈ L w, m ∈ M)
    (long : (bad.length + 2 * (X.length + 1) * words B W : Nat) + 2 < q - p) :
    ∃ (w : Int) (k : Nat), 0 < k ∧ LineIn p q w ∧ LineIn p q (w + 2 * k) ∧ w ∉ bad ∧
      w + 2 * k ∉ bad ∧ (∀ x ∈ X, x < w ∨ w + 2 * k < x) ∧ L w = L (w + 2 * k) := by
  -- the lines of the gap without the bad ones
  let all := lines p (q - p - 2).toNat
  have inside : ∀ w ∈ all, LineIn p q w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hi
    constructor <;> omega
  let rest := all.filter fun w => decide (w ∉ bad)
  have nd : all.Nodup := lines_nodup _ _
  have size : all.length = (q - p - 2).toNat := by simp [all, lines]
  have parts := split_length (fun w => decide (w ∉ bad)) all
  have lost : (all.filter fun w => !decide (w ∉ bad)).length ≤ bad.length := by
    refine nodup_le (nd.filter _) fun x hx => ?_
    simpa using (List.mem_filter.mp hx).2
  have good : ∀ w ∈ rest, LineIn p q w ∧ w ∉ bad := fun w hw =>
    ⟨inside w (List.mem_filter.mp hw).1, of_decide_eq_true (List.mem_filter.mp hw).2⟩
  have much : 2 * (X.length + 1) * words B W < rest.length := by
    show _ < (all.filter fun w => decide (w ∉ bad)).length
    omega
  -- first the lists, then the place between the protected lines, then the parity
  have cols := lists_length M W few B
  obtain ⟨l₁, nd₁, in₁, big₁, same₁⟩ := pigeon L (2 * (X.length + 1)) (lists M B) rest (nd.filter _)
    (fun w hw => mem_lists M B _ (short w (good w hw).1 (good w hw).2).1
      (short w (good w hw).1 (good w hw).2).2)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ cols) (by rw [Nat.mul_comm]; exact much))
  obtain ⟨l₂, nd₂, in₂, big₂, same₂⟩ := pigeon (before X) 2 (List.range (X.length + 1)) l₁ nd₁
    (fun w _ => List.mem_range.mpr (Nat.lt_succ_of_le (before_le X w)))
    (by rw [List.length_range, Nat.mul_comm]; exact big₁)
  obtain ⟨l₃, nd₃, in₃, big₃, same₃⟩ := pigeon (fun w : Int => w % 2) 1 [0, 1] l₂ nd₂
    (fun w _ => by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) (by simpa using big₂)
  -- two of them
  match l₃, nd₃, in₃, big₃, same₃ with
  | v :: w :: l, nd₃, in₃, _, same₃ =>
    have hv : v ∈ v :: w :: l := List.mem_cons_self
    have hw : w ∈ v :: w :: l := List.mem_cons_of_mem _ List.mem_cons_self
    have ne : v ≠ w := fun h => (List.nodup_cons.mp nd₃).1 (h ▸ List.mem_cons_self)
    have pair : ∀ v w : Int, v ∈ l₂ → w ∈ l₂ → v % 2 = w % 2 → v < w →
        ∃ (w : Int) (k : Nat), 0 < k ∧ LineIn p q w ∧ LineIn p q (w + 2 * k) ∧ w ∉ bad ∧
          w + 2 * k ∉ bad ∧ (∀ x ∈ X, x < w ∨ w + 2 * k < x) ∧ L w = L (w + 2 * k) := by
      intro v w hv hw par lt
      have e : w = v + 2 * ((w - v) / 2).toNat := by omega
      have gv := good v (in₁ v (in₂ v hv))
      have gw := good w (in₁ w (in₂ w hw))
      refine ⟨v, ((w - v) / 2).toNat, by omega, gv.1, ?_, gv.2, ?_, ?_, ?_⟩
      · rw [← e]; exact gw.1
      · rw [← e]; exact gw.2
      · rw [← e]
        intro x hx
        have xv : x ≠ v := fun h => gv.2 (h ▸ sub x hx)
        have xw : x ≠ w := fun h => gw.2 (h ▸ sub x hx)
        by_cases h1 : x < v
        · exact Or.inl h1
        · by_cases h2 : w < x
          · exact Or.inr h2
          · have := before_lt X (v := v) (w := w) hx (by omega) (by omega)
            have := same₂ v hv w hw
            omega
      · rw [← e]; exact same₁ v (in₂ v hv) w (in₂ w hw)
    have par := same₃ v hv w hw
    rcases Int.lt_or_gt_of_ne ne with h | h
    · exact pair v w (in₃ v hv) (in₃ w hw) par h
    · exact pair w v (in₃ w hw) (in₃ v hv) par.symm h

/-! ## Small facts about counting -/

/-- Something that never happens more than `B` times stops to happen. -/
theorem last_time (f : Nat → Nat) (B : Nat) (most : ∀ t, f t ≤ B) : ∃ N, ∀ t, f t ≤ f N := by
  apply Classical.byContradiction
  intro no
  have more : ∀ N, ∃ t, f N < f t := fun N => Classical.byContradiction fun h =>
    no ⟨N, fun t => Nat.le_of_not_lt fun lt => h ⟨t, lt⟩⟩
  have grows : ∀ n, ∃ t, n ≤ f t := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨s, hs⟩ := more t
      exact ⟨s, by omega⟩
  obtain ⟨t, ht⟩ := grows (B + 1)
  have := most t
  omega

/-- Finitely many things that each hold from some time on hold together at some time. -/
theorem common_time {α : Type} (P : α → Nat → Prop) (later : ∀ x s t, s ≤ t → P x s → P x t) :
    ∀ l : List α, (∀ x ∈ l, ∃ t, P x t) → ∃ t, ∀ x ∈ l, P x t := by
  intro l
  induction l with
  | nil => intro _; exact ⟨0, fun x hx => absurd hx List.not_mem_nil⟩
  | cons x l ih =>
    intro h
    obtain ⟨t, ht⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨s, hs⟩ := h x List.mem_cons_self
    refine ⟨max s t, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact later _ _ _ (Nat.le_max_left _ _) hs
    · exact later _ _ _ (Nat.le_max_right _ _) (ht y hy)

/-- The first time that something fails. -/
theorem first_failure (P : Nat → Prop) (zero : P 0) (fails : ¬∀ t, P t) : ∃ t, P t ∧ ¬P (t + 1) := by
  apply Classical.byContradiction
  intro no
  refine fails fun t => ?_
  induction t with
  | zero => exact zero
  | succ t ih => exact Classical.byContradiction fun h => no ⟨t, ih, h⟩

/-- At most `k` things ever have a property that is kept, if at every time at most `k` have it. -/
theorem atMost_ever {α : Type} (k : Nat) (P : α → Nat → Prop) (later : ∀ x s t, s ≤ t → P x s → P x t)
    (most : ∀ t, AtMost k fun x => P x t) : AtMost k fun x => ∃ t, P x t := by
  intro l nd h
  obtain ⟨t, ht⟩ := common_time P later l h
  exact most t l nd ht

end ThinWalks.Pumping
