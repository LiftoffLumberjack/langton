module

public import AntSurgery.Defs
import AntSurgery.Walk

/-!
# The retreat of a zone

The lemma of the section "Nodes with fewer squares" on two lines and a new square inside of a visit.
The first theorem is the one of the article, with the gap below the new square; the second one is its
mirror image, with the gap above.
-/

namespace AntSurgery

open Walk

public section

/-- After `n` steps the ant stands in the part `x ≤ a ≤ y`. -/
@[expose] def Inside (a : World) (x y : Int) (n : Nat) : Prop :=
  x ≤ val (run n a).pos ∧ val (run n a).pos ≤ y

/-- Step `n` enters the part `x ≤ a ≤ y`; a visit begins. -/
@[expose] def Enters (a : World) (x y : Int) (n : Nat) : Prop :=
  ¬Inside a x y n ∧ Inside a x y (n + 1)

instance (a : World) (x y : Int) (n : Nat) : Decidable (Enters a x y n) :=
  inferInstanceAs (Decidable (¬(_ ∧ _) ∧ _ ∧ _))

/-- The number of the visit to which step `n` belongs: so many visits have begun with the steps
`0, …, n`. -/
@[expose] def visit (a : World) (x y : Int) (n : Nat) : Nat :=
  ((List.range (n + 1)).filter fun i => decide (Enters a x y i)).length

/-- The crossing list of the line `w` in the first `n` steps, with the numbers of the visits. -/
@[expose] def numbered (a : World) (x y w : Int) (n : Nat) : List (Nat × Fin 4 × Int) :=
  ((List.range n).filter fun i => decide (Crosses a w i)).map fun i => (visit a x y i, mark a i)

/-- The lists of the lines `w` and `w'` agree with the numbers of the visits, and they are finite. -/
@[expose] def SameVisits (a : World) (x y w w' : Int) : Prop :=
  ∃ N, ∀ n, N ≤ n → numbered a x y w n = numbered a x y w N ∧ numbered a x y w' n = numbered a x y w' N ∧
    numbered a x y w N = numbered a x y w' N

/-- The retreat of the part is at most `r`: from any step of a visit to any later one the ant falls
back by at most `r` values, against the direction in which it came in. Here step `e` enters, and the
ant is inside at the times `e + 1, …, m`. -/
@[expose] def Retreat (a : World) (x y : Int) (r : Nat) : Prop :=
  ∀ e n m, Enters a x y e → e < n → n ≤ m → (∀ i, e < i → i ≤ m → Inside a x y i) →
    (val (run e a).pos < x → val (run n a).pos - r ≤ val (run m a).pos) ∧
      (y < val (run e a).pos → val (run m a).pos ≤ val (run n a).pos + r)

end

/-! ## Counting -/

/-- How many of the numbers below `n` have the property. -/
def count (P : Nat → Bool) (n : Nat) : Nat := ((List.range n).filter P).length

theorem count_succ (P : Nat → Bool) (n : Nat) : count P (n + 1) = count P n + if P n then 1 else 0 := by
  unfold count
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : P n <;> simp [h]

theorem count_le (P : Nat → Bool) {m n : Nat} (h : m ≤ n) : count P m ≤ count P n := by
  induction n with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · have := ih (Nat.le_of_lt_succ h)
      rw [count_succ]
      omega
    · rw [h]; exact Nat.le_refl _

theorem count_lt (P : Nat → Bool) {m i n : Nat} (hm : m ≤ i) (hn : i < n) (hi : P i = true) :
    count P m < count P n := by
  have a := count_le P hm
  have b := count_le P (Nat.succ_le_of_lt hn)
  rw [Nat.succ_eq_add_one, count_succ, hi] at b
  simp only [ite_true] at b
  omega

theorem count_congr {P Q : Nat → Bool} {n : Nat} (h : ∀ i, i < n → P i = Q i) : count P n = count Q n := by
  unfold count
  rw [List.filter_congr fun i hi => h i (List.mem_range.mp hi)]

/-- If `Q` has the numbers of `P` below `t`, and none from `t` on. -/
theorem count_cut {P Q : Nat → Bool} {t N : Nat} (h : t ≤ N) (low : ∀ i, i < t → Q i = P i)
    (high : ∀ i, t ≤ i → i < N → Q i = false) : count Q N = count P t := by
  induction N with
  | zero => rw [Nat.le_zero.mp h]; rfl
  | succ N ih =>
    rcases Nat.lt_or_eq_of_le h with h | h
    · rw [count_succ, high N (Nat.le_of_lt_succ h) (Nat.lt_succ_self N),
        ih (Nat.le_of_lt_succ h) fun i hi hn => high i hi (Nat.lt_succ_of_lt hn)]
      rfl
    · rw [← h]; exact count_congr low

/-! ## The values alone

Only the values of the squares matter here: a sequence `f` that changes by one in every step. -/

abbrev inside (f : Nat → Int) (x y : Int) (n : Nat) : Prop := x ≤ f n ∧ f n ≤ y

abbrev enters (f : Nat → Int) (x y : Int) (n : Nat) : Prop := ¬inside f x y n ∧ inside f x y (n + 1)

abbrev crosses (f : Nat → Int) (w : Int) (n : Nat) : Prop := ¬(f n < w ↔ f (n + 1) < w)

abbrev number (f : Nat → Int) (x y : Int) (n : Nat) : Nat := count (fun i => decide (enters f x y i)) (n + 1)

/-- The step with which the present visit has begun. -/
theorem entry (f : Nat → Int) (x y : Int) (out : ¬inside f x y 0) (t : Nat) (here : inside f x y t) :
    ∃ e, e < t ∧ enters f x y e ∧ ∀ i, e < i → i ≤ t → inside f x y i := by
  induction t with
  | zero => exact absurd here out
  | succ t ih =>
    by_cases h : inside f x y t
    · obtain ⟨e, he, hent, all⟩ := ih h
      refine ⟨e, by omega, hent, fun i hi hle => ?_⟩
      rcases Nat.lt_or_eq_of_le hle with l | l
      · exact all i hi (Nat.le_of_lt_succ l)
      · rw [l]; exact here
    · refine ⟨t, Nat.lt_succ_self t, ⟨h, here⟩, fun i hi hle => ?_⟩
      have : i = t + 1 := by omega
      rw [this]; exact here

/-- If no visit begins in the steps `e + 1, …, i`, and the ant is inside at the end, it was inside all
the time. -/
theorem no_entry (f : Nat → Int) (x y : Int) (e i : Nat) (none : ∀ j, e < j → j ≤ i → ¬enters f x y j)
    (touch : inside f x y i ∨ inside f x y (i + 1)) (hi : e < i) :
    ∀ j, e < j → j ≤ i → inside f x y j := by
  have last : inside f x y i := by
    apply Classical.byContradiction
    intro h
    exact none i hi (Nat.le_refl _) ⟨h, touch.resolve_left h⟩
  have down : ∀ d, d < i - e → inside f x y (i - d) := by
    intro d
    induction d with
    | zero => exact fun _ => last
    | succ d ih =>
      intro hd
      have up := ih (by omega)
      apply Classical.byContradiction
      intro h
      have eq : i - (d + 1) + 1 = i - d := by omega
      exact none (i - (d + 1)) (by omega) (by omega) ⟨h, by rw [eq]; exact up⟩
  intro j hj hle
  have := down (i - j) (by omega)
  rwa [show i - (i - j) = j by omega] at this

/-- One line, and a time `t` inside of a visit. The crossings before `t` are those whose visit has a
number below `V`, and `V` is the same for all lines. The line `w = x = f t - r` is left out: the step
that leaves may cross it. -/
theorem retreat_line (f : Nat → Int) (one : ∀ n, f (n + 1) = f n + 1 ∨ f (n + 1) = f n - 1) (x y : Int)
    (r : Nat) (out : ¬inside f x y 0)
    (falls : ∀ e n m, enters f x y e → e < n → n ≤ m → (∀ i, e < i → i ≤ m → inside f x y i) →
      (f e < x → f n - r ≤ f m) ∧ (y < f e → f m ≤ f n + r))
    (t : Nat) (here : inside f x y t) :
    ∃ V, ∀ w, x ≤ w → w ≤ f t - r → ¬(w = x ∧ w = f t - r) → ∀ N, t ≤ N →
      count (fun i => decide (crosses f w i) && decide (number f x y i < V)) N =
        count (fun i => decide (crosses f w i)) t := by
  obtain ⟨e, he, hent, all⟩ := entry f x y out t here
  let P : Nat → Bool := fun i => decide (enters f x y i)
  have hP : P e = true := decide_eq_true hent
  have atEnd : count P t = count P (e + 1) :=
    count_cut he (fun _ _ => rfl) fun i hi ht => decide_eq_false fun h =>
      h.1 (all i hi (Nat.le_of_lt ht))
  have atBegin : count P (e + 1) = count P e + 1 := by rw [count_succ, hP]; rfl
  have side : f e < x ∨ y < f e := by
    have := hent.1
    omega
  rcases side with side | side
  · -- The visit came from below: all its crossings lie before `t`.
    refine ⟨count P (e + 1) + 1, fun w hx hw ne N hN => count_cut hN ?_ ?_⟩
    · intro i hi
      have : number f x y i < count P (e + 1) + 1 := by
        have := count_le P (show i + 1 ≤ t from hi)
        show count P (i + 1) < _
        omega
      simp only [this, decide_true, Bool.and_true]
    · intro i hi _
      apply Classical.byContradiction
      intro h
      simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨cross, le⟩ := h
      have le : count P (i + 1) ≤ count P (e + 1) := Nat.le_of_lt_succ le
      have none : ∀ j, e < j → j ≤ i → ¬enters f x y j := by
        intro j hj hji ent
        have := count_lt P (show e + 1 ≤ j from hj) (show j < i + 1 by omega) (decide_eq_true ent)
        omega
      have step := one i
      have := here.2
      have ins := no_entry f x y e i none (by omega) (by omega)
      have back := (falls e t i hent he hi ins).1 side
      have := ins i (by omega) (Nat.le_refl _)
      by_cases next : inside f x y (i + 1)
      · have := (falls e t (i + 1) hent he (by omega) (by
          intro j hj hji
          rcases Nat.lt_or_eq_of_le hji with l | l
          · exact ins j hj (Nat.le_of_lt_succ l)
          · rw [l]; exact next)).1 side
        omega
      · omega
  · -- The visit came from above: all its crossings come after `t`.
    refine ⟨count P (e + 1), fun w hx hw ne N hN => count_cut hN ?_ ?_⟩
    · intro i hi
      by_cases early : i < e
      · have : number f x y i < count P (e + 1) := by
          have := count_le P (show i + 1 ≤ e from early)
          show count P (i + 1) < _
          omega
        simp only [this, decide_true, Bool.and_true]
      · have none : ¬crosses f w i := by
          have step := one i
          have := here.2
          have next := (falls e (i + 1) t hent (by omega) hi all).2 side
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt early) with l | l
          · have := (falls e i t hent l (Nat.le_of_lt hi) all).2 side
            omega
          · rw [l] at side
            omega
        simp only [none, decide_false, Bool.false_and]
    · intro i hi _
      have : ¬number f x y i < count P (e + 1) := by
        have := count_le P (show e + 1 ≤ i + 1 by omega)
        show ¬count P (i + 1) < _
        omega
      simp only [this, decide_false, Bool.and_false]

/-- Two lines whose crossings are equally many in every visit. -/
theorem retreat_values (f : Nat → Int) (one : ∀ n, f (n + 1) = f n + 1 ∨ f (n + 1) = f n - 1) (x y : Int)
    (r : Nat) (out : ¬inside f x y 0)
    (falls : ∀ e n m, enters f x y e → e < n → n ≤ m → (∀ i, e < i → i ≤ m → inside f x y i) →
      (f e < x → f n - r ≤ f m) ∧ (y < f e → f m ≤ f n + r))
    (w w' : Int) (hx : x ≤ w ∧ x ≤ w') (t : Nat) (here : inside f x y t) (hw : w ≤ f t - r ∧ w' ≤ f t - r)
    (N : Nat) (hN : t ≤ N)
    (same : ∀ V, count (fun i => decide (crosses f w i) && decide (number f x y i < V)) N =
      count (fun i => decide (crosses f w' i) && decide (number f x y i < V)) N) :
    count (fun i => decide (crosses f w i)) t = count (fun i => decide (crosses f w' i)) t := by
  by_cases e : w = w'
  · rw [e]
  · obtain ⟨V, all⟩ := retreat_line f one x y r out falls t here
    rw [← all w hx.1 hw.1 (by omega) N hN, ← all w' hx.2 hw.2 (by omega) N hN]
    exact same V

/-- The mirror image of `retreat_values`. -/
theorem retreat_mirror (f : Nat → Int) (one : ∀ n, f (n + 1) = f n + 1 ∨ f (n + 1) = f n - 1) (x y : Int)
    (r : Nat) (out : ¬inside f x y 0)
    (falls : ∀ e n m, enters f x y e → e < n → n ≤ m → (∀ i, e < i → i ≤ m → inside f x y i) →
      (f e < x → f n - r ≤ f m) ∧ (y < f e → f m ≤ f n + r))
    (w w' : Int) (hy : w ≤ y + 1 ∧ w' ≤ y + 1) (t : Nat) (here : inside f x y t)
    (hw : f t + r < w ∧ f t + r < w') (N : Nat) (hN : t ≤ N)
    (same : ∀ V, count (fun i => decide (crosses f w i) && decide (number f x y i < V)) N =
      count (fun i => decide (crosses f w' i) && decide (number f x y i < V)) N) :
    count (fun i => decide (crosses f w i)) t = count (fun i => decide (crosses f w' i)) t := by
  have ins : ∀ n, inside (fun n => -f n) (-y) (-x) n ↔ inside f x y n := by
    intro n
    show -y ≤ -f n ∧ -f n ≤ -x ↔ x ≤ f n ∧ f n ≤ y
    omega
  have ent : ∀ n, enters (fun n => -f n) (-y) (-x) n ↔ enters f x y n := fun n =>
    and_congr (not_congr (ins n)) (ins (n + 1))
  have crs : ∀ w n, crosses (fun n => -f n) (1 - w) n ↔ crosses f w n := by
    intro w n
    show ¬(-f n < 1 - w ↔ -f (n + 1) < 1 - w) ↔ ¬(f n < w ↔ f (n + 1) < w)
    omega
  have num : ∀ n, number (fun n => -f n) (-y) (-x) n = number f x y n := fun n =>
    count_congr fun i _ => decide_eq_decide.mpr (ent i)
  have turned := retreat_values (fun n => -f n)
    (fun n => by
      have := one n
      show -f (n + 1) = -f n + 1 ∨ -f (n + 1) = -f n - 1
      omega)
    (-y) (-x) r (fun h => out ((ins 0).mp h))
    (fun e n m he hn hm all => by
      have h := falls e n m ((ent e).mp he) hn hm fun i hi hle => (ins i).mp (all i hi hle)
      show (-f e < -y → -f n - r ≤ -f m) ∧ (-x < -f e → -f m ≤ -f n + r)
      exact ⟨fun s => by have := h.2 (by omega); omega, fun s => by have := h.1 (by omega); omega⟩)
    (1 - w) (1 - w') (by omega) t ((ins t).mpr here)
    (by show 1 - w ≤ -f t - r ∧ 1 - w' ≤ -f t - r; omega) N hN
    (fun V => by simp only [crs, num]; exact same V)
  simp only [crs] at turned
  exact turned

/-! ## The walk -/

theorem val_succ (a : World) (n : Nat) :
    val (run (n + 1) a).pos = val (run n a).pos + 1 ∨ val (run (n + 1) a).pos = val (run n a).pos - 1 := by
  rw [pos_succ]
  generalize (run (n + 1) a).dir = d
  unfold val plus
  match d with
  | 0 | 1 | 2 | 3 => simp only [unit]; omega

theorem crossings_count (a : World) (w : Int) (n : Nat) :
    (crossings a w n).length = count (fun i => decide (Crosses a w i)) n := by
  unfold crossings count
  rw [List.length_map]

theorem numbered_count (a : World) (x y w : Int) (n V : Nat) :
    ((numbered a x y w n).filter fun c => decide (c.1 < V)).length =
      count (fun i => decide (Crosses a w i) && decide (visit a x y i < V)) n := by
  unfold numbered count
  rw [List.filter_map, List.length_map, List.filter_filter]
  congr 1
  exact List.filter_congr fun i _ => Bool.and_comm _ _

/-- Equal lists with numbers give equal numbers of crossings in the visits below any `V`. -/
theorem SameVisits.count {a : World} {x y w w' : Int} (same : SameVisits a x y w w') (t : Nat) :
    ∃ N, t ≤ N ∧ ∀ V, count (fun i => decide (Crosses a w i) && decide (visit a x y i < V)) N =
      count (fun i => decide (Crosses a w' i) && decide (visit a x y i < V)) N := by
  obtain ⟨N, h⟩ := same
  refine ⟨max N t, Nat.le_max_right .., fun V => ?_⟩
  obtain ⟨p, q, e⟩ := h (max N t) (Nat.le_max_left ..)
  rw [← numbered_count, ← numbered_count, p, q, e]

public section

/-- **The retreat.** Let the lists of two lines `w` and `w'` in the part `x ≤ a ≤ y` agree with the
numbers of the visits, let the retreat of the part be at most `r`, and let both lines lie at or below
`c - r`. When the ant stands in the part on a square with the value `c`, both lines have been crossed
equally often. For the first visit of a new square `q` with the value `c` this is the lemma of the
article. -/
theorem retreat (S : List Square) (x y w w' c : Int) (r t : Nat) (out : ¬(x ≤ 0 ∧ 0 ≤ y))
    (lines : x ≤ w ∧ x ≤ w') (below : w ≤ c - r ∧ w' ≤ c - r)
    (same : SameVisits (start S) x y w w') (falls : Retreat (start S) x y r)
    (here : val (run t (start S)).pos = c) (part : x ≤ c ∧ c ≤ y) :
    (crossings (start S) w t).length = (crossings (start S) w' t).length := by
  obtain ⟨N, hN, equal⟩ := same.count t
  rw [crossings_count, crossings_count]
  subst here
  exact retreat_values (fun n => val (run n (start S)).pos) (val_succ _) x y r out falls w w' lines t part
    below N hN equal

/-- The mirror image: the gap lies above the new square, and both lines lie above `c + r`. -/
theorem retreat_above (S : List Square) (x y w w' c : Int) (r t : Nat) (out : ¬(x ≤ 0 ∧ 0 ≤ y))
    (lines : w ≤ y + 1 ∧ w' ≤ y + 1) (above : c + r < w ∧ c + r < w')
    (same : SameVisits (start S) x y w w') (falls : Retreat (start S) x y r)
    (here : val (run t (start S)).pos = c) (part : x ≤ c ∧ c ≤ y) :
    (crossings (start S) w t).length = (crossings (start S) w' t).length := by
  obtain ⟨N, hN, equal⟩ := same.count t
  rw [crossings_count, crossings_count]
  subst here
  exact retreat_mirror (fun n => val (run n (start S)).pos) (val_succ _) x y r out falls w w' lines t part
    above N hN equal

end

end AntSurgery
