module

public import AntSurgery.Defs
import AntSurgery.Walk

/-!
# Common limits

Lemma `fair` of the section "Nodes with fewer squares", both parts. A start of a node is described by
the periods that its gaps lose; a gap that loses a negative number of periods is longer than in the
node.
-/

namespace AntSurgery

open Walk

public section

/-- The lengths that a node stands for. Gap `i` may lose at most `lose i` periods, in multiples of
`by_ i`, and every entry `(I, m)` of `limits` says that the gaps of the set `I` together lose at most
`m` periods. The gaps are the elements of `G`. -/
structure Lengths (G : Type) where
  lose : G → Nat
  by_ : G → Nat
  limits : List (List G × Int)

variable {G : Type}

/-- The start in which each gap `i` loses `x i` periods belongs to the node. -/
@[expose] def Lengths.Has (A : Lengths G) (x : G → Int) : Prop :=
  (∀ i, x i ≤ A.lose i ∧ (A.by_ i : Int) ∣ x i) ∧ ∀ l ∈ A.limits, (l.1.map x).sum ≤ l.2

/-- The lists in the limits are nonempty sets: no gap is named twice. -/
@[expose] def Lengths.Sets (A : Lengths G) : Prop := ∀ l ∈ A.limits, l.1.Nodup ∧ l.1 ≠ []

variable [DecidableEq G]

/-- What the gaps of `I` other than `i` may lose together, if one looks at each of them alone. -/
@[expose] def Lengths.others (A : Lengths G) (I : List G) (i : G) : Int :=
  ((I.filter fun j => decide (j ≠ i)).map fun j => (A.lose j : Int)).sum

/-- The definition of a fair node. -/
@[expose] def Lengths.Fair (A : Lengths G) : Prop :=
  ∀ l ∈ A.limits, ∀ i ∈ l.1, A.others l.1 i ≤ l.2

/-- The set `I` without the gap `i`, as a set of the gaps that are left. -/
@[expose] def without (i : G) (I : List G) : List { j : G // j ≠ i } :=
  I.filterMap fun j => if h : j ≠ i then some ⟨j, h⟩ else none

end

variable {G : Type} [DecidableEq G]

theorem without_self {i a : G} (h : a = i) (I : List G) : without i (a :: I) = without i I := by
  simp [without, h]

theorem without_cons {i a : G} (h : a ≠ i) (I : List G) : without i (a :: I) = ⟨a, h⟩ :: without i I := by
  simp [without, h]

/-- Sums over the gaps that are left. -/
theorem without_map {α : Type} (i : G) (I : List G) (f : G → α) :
    (without i I).map (fun j => f j.1) = (I.filter fun j => decide (j ≠ i)).map f := by
  induction I with
  | nil => rfl
  | cons a I ih =>
    by_cases h : a = i
    · rw [without_self h, ih, List.filter_cons, case_no (by simp [h])]
    · rw [without_cons h, List.map_cons, ih, List.filter_cons, case_yes (by simp [h]), List.map_cons]

theorem without_mem {i : G} {I : List G} {j : { j : G // j ≠ i }} : j ∈ without i I ↔ j.1 ∈ I := by
  unfold without
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, e⟩
    by_cases h : a = i
    · simp [h] at e
    · simp [h] at e
      rw [← e]
      exact ha
  · exact fun h => ⟨j.1, h, by simp [j.2]⟩

theorem without_filter (i : G) (j : { j : G // j ≠ i }) (I : List G) :
    (without i I).filter (fun l => decide (l ≠ j)) = without i (I.filter fun l => decide (l ≠ j.1)) := by
  induction I with
  | nil => rfl
  | cons a I ih =>
    by_cases h : a = i
    · have ne : a ≠ j.1 := fun e => j.2 (e.symm.trans h)
      rw [without_self h, ih, List.filter_cons, case_yes (decide_eq_true ne), without_self h]
    · by_cases g : a = j.1
      · have : (⟨a, h⟩ : { j : G // j ≠ i }) = j := Subtype.ext g
        rw [without_cons h, List.filter_cons, case_no (by simp [this]), ih, List.filter_cons,
          case_no (by simp [g])]
      · have : (⟨a, h⟩ : { j : G // j ≠ i }) ≠ j := fun e => g (congrArg Subtype.val e)
        rw [without_cons h, List.filter_cons, case_yes (decide_eq_true this), ih, List.filter_cons,
          case_yes (decide_eq_true g), without_cons h]

theorem without_nodup {i : G} {I : List G} (h : I.Nodup) : (without i I).Nodup := by
  induction I with
  | nil => exact List.nodup_nil
  | cons a I ih =>
    rw [List.nodup_cons] at h
    by_cases e : a = i
    · rw [without_self e]
      exact ih h.2
    · rw [without_cons e, List.nodup_cons]
      exact ⟨fun m => h.1 (without_mem.mp m), ih h.2⟩

/-- A set without `i` is empty only if the set is empty or `i` alone. -/
theorem without_nil {i : G} {I : List G} (nodup : I.Nodup) (some : I ≠ []) (more : I ≠ [i]) :
    without i I ≠ [] := by
  intro none
  have only : ∀ a ∈ I, a = i := by
    intro a ha
    apply Classical.byContradiction
    intro h
    have := (without_mem (j := ⟨a, h⟩)).mpr ha
    rw [none] at this
    exact absurd this List.not_mem_nil
  match I, some, more, nodup, only with
  | [a], _, more, _, only => exact more (by rw [only a (List.mem_cons_self ..)])
  | a :: b :: I, _, _, nodup, only =>
    have ha := only a (List.mem_cons_self ..)
    have hb := only b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rw [List.nodup_cons] at nodup
    exact nodup.1 (by rw [ha, hb]; exact List.mem_cons_self ..)

/-- One gap apart, then the sum over the others. -/
theorem sum_apart {I : List G} (nodup : I.Nodup) {i : G} (mem : i ∈ I) (f : G → Int) :
    (I.map f).sum = f i + ((I.filter fun j => decide (j ≠ i)).map f).sum := by
  induction I with
  | nil => exact absurd mem List.not_mem_nil
  | cons a I ih =>
    rw [List.nodup_cons] at nodup
    by_cases h : a = i
    · subst h
      have : I.filter (fun j => decide (j ≠ a)) = I := by
        rw [List.filter_eq_self]
        exact fun j hj => decide_eq_true fun e => nodup.1 (e ▸ hj)
      rw [List.filter_cons, case_no (by simp), this, List.map_cons, List.sum_cons]
    · have mem : i ∈ I := (List.mem_cons.mp mem).resolve_left fun e => h e.symm
      rw [List.filter_cons, case_yes (by simp [h]), List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, ih nodup.2 mem]
      omega

theorem filter_out {I : List G} {i : G} (out : i ∉ I) : I.filter (fun j => decide (j ≠ i)) = I := by
  rw [List.filter_eq_self]
  exact fun j hj => decide_eq_true fun e => out (e ▸ hj)

omit [DecidableEq G] in
theorem sum_nonneg (I : List G) (f : G → Nat) : 0 ≤ (I.map fun j => (f j : Int)).sum := by
  induction I with
  | nil => exact Int.le_refl _
  | cons a I ih =>
    rw [List.map_cons, List.sum_cons]
    omega

omit [DecidableEq G] in
theorem sum_zero (I : List G) (x : G → Int) (zero : ∀ j ∈ I, x j = 0) : (I.map x).sum = 0 := by
  induction I with
  | nil => rfl
  | cons a I ih =>
    rw [List.map_cons, List.sum_cons, zero a (List.mem_cons_self ..),
      ih fun j hj => zero j (List.mem_cons_of_mem _ hj)]
    rfl

omit [DecidableEq G] in
theorem sum_add (I : List G) (x y : G → Int) :
    (I.map fun j => x j + y j).sum = (I.map x).sum + (I.map y).sum := by
  induction I with
  | nil => rfl
  | cons a I ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- In a fair node a limit for `i` and another gap allows all that `i` may lose. -/
theorem Lengths.Fair.single {A : Lengths G} (sets : A.Sets) (fair : A.Fair) {l : List G × Int} (hl : l ∈ A.limits) {i j : G}
    (hi : i ∈ l.1) (hj : j ∈ l.1) (ne : j ≠ i) :
    (A.lose i : Int) + A.others (l.1.filter fun k => decide (k ≠ j)) i ≤ l.2 := by
  have h := fair l hl j hj
  have nodup := (sets l hl).1
  have mem : i ∈ l.1.filter fun k => decide (k ≠ j) :=
    List.mem_filter.mpr ⟨hi, decide_eq_true fun e => ne e.symm⟩
  unfold Lengths.others at h ⊢
  rwa [sum_apart (nodup.filter _) mem] at h

public section

/-- The node with gap `i` closed at the length that loses `q` periods. The other gaps keep what they
may lose. A common limit of `i` and others becomes a limit of the others and is smaller by `q`; a
limit for `i` alone goes. -/
@[expose] def Lengths.close (A : Lengths G) (i : G) (q : Nat) : Lengths { j : G // j ≠ i } where
  lose j := A.lose j.1
  by_ j := A.by_ j.1
  limits := (A.limits.filter fun l => decide (l.1 ≠ [i])).map fun l =>
    (without i l.1, if i ∈ l.1 then l.2 - q else l.2)

theorem close_sets (A : Lengths G) (sets : A.Sets) (i : G) (q : Nat) : (A.close i q).Sets := by
  intro l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  have hm := List.mem_filter.mp hm
  have := sets m hm.1
  exact ⟨without_nodup this.1, without_nil this.1 this.2 (of_decide_eq_true hm.2)⟩

/-- **Fair limits, part 1, the start.** Let a node be fair and let `q` be a multiple of `u i`, at most
as large as what gap `i` may lose. If gap `i` loses `q` periods and the other gaps have the lengths of
the node itself, this is a start of the node, unless a limit for gap `i` alone forbids it. -/
theorem fair_start (A : Lengths G) (sets : A.Sets) (fair : A.Fair) (i : G) (q : Nat)
    (steps : A.by_ i ∣ q) (most : q ≤ A.lose i) (alone : ∀ l ∈ A.limits, l.1 = [i] → (q : Int) ≤ l.2) :
    A.Has fun j => if j = i then (q : Int) else 0 := by
  constructor
  · intro j
    by_cases h : j = i
    · subst h
      simp only [ite_true]
      exact ⟨by omega, Int.ofNat_dvd.mpr steps⟩
    · simp only [h, ite_false]
      exact ⟨by omega, Int.dvd_zero _⟩
  · intro l hl
    obtain ⟨nodup, some⟩ := sets l hl
    by_cases hi : i ∈ l.1
    · have rest : ((l.1.filter fun j => decide (j ≠ i)).map fun j => if j = i then (q : Int) else 0).sum = 0 :=
        sum_zero _ _ fun j hj => case_no (of_decide_eq_true (List.mem_filter.mp hj).2)
      rw [sum_apart nodup hi, rest, case_yes rfl]
      by_cases one : l.1 = [i]
      · have := alone l hl one
        omega
      · have more := without_nil nodup some one
        obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ more
        have := fair.single sets hl hi (without_mem.mp hj) j.2
        have := sum_nonneg ((l.1.filter fun k => decide (k ≠ j.1)).filter fun k => decide (k ≠ i)) A.lose
        unfold Lengths.others at *
        omega
    · rw [sum_zero _ _ fun j hj => case_no fun e : j = i => hi (e ▸ hj)]
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ some
      have := fair l hl j hj
      have := sum_nonneg (l.1.filter fun k => decide (k ≠ j)) A.lose
      unfold Lengths.others at *
      omega

/-- The closed node stands for exactly the starts of the node in which gap `i` loses `q` periods. -/
theorem close_has (A : Lengths G) (sets : A.Sets) (i : G) (q : Nat) (steps : A.by_ i ∣ q)
    (most : q ≤ A.lose i)
    (alone : ∀ l ∈ A.limits, l.1 = [i] → (q : Int) ≤ l.2) (x : G → Int) (hx : x i = q) :
    (A.close i q).Has (fun j => x j.1) ↔ A.Has x := by
  have sums : ∀ l ∈ A.limits, (((without i l.1).map fun j => x j.1).sum ≤ (if i ∈ l.1 then l.2 - q else l.2) ↔
      (l.1.map x).sum ≤ l.2) := by
    intro l hl
    rw [without_map i l.1 x]
    by_cases hi : i ∈ l.1
    · rw [case_yes hi, sum_apart (sets l hl).1 hi x, hx]
      omega
    · rw [case_no hi, filter_out hi]
  constructor
  · intro h
    refine ⟨fun j => ?_, fun l hl => ?_⟩
    · by_cases e : j = i
      · subst e
        rw [hx]
        exact ⟨by omega, Int.ofNat_dvd.mpr steps⟩
      · exact h.1 ⟨j, e⟩
    · by_cases one : l.1 = [i]
      · have := alone l hl one
        rw [one]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hx]
        omega
      · exact (sums l hl).mp (h.2 (without i l.1, if i ∈ l.1 then l.2 - q else l.2)
          (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, decide_eq_true one⟩, rfl⟩))
  · intro h
    refine ⟨fun j => h.1 j.1, fun l hl => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    exact (sums m (List.mem_filter.mp hm).1).mpr (h.2 m (List.mem_filter.mp hm).1)

/-- **Fair limits, part 1, the new node.** The node with gap `i` closed is fair again. -/
theorem fair_close (A : Lengths G) (sets : A.Sets) (fair : A.Fair) (i : G) (q : Nat)
    (most : q ≤ A.lose i) : (A.close i q).Fair := by
  intro l hl j hj
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  have hm := (List.mem_filter.mp hm).1
  have hj : j.1 ∈ m.1 := without_mem.mp hj
  have sum : (A.close i q).others (without i m.1) j =
      (((m.1.filter fun k => decide (k ≠ j.1)).filter fun k => decide (k ≠ i)).map
        fun k => (A.lose k : Int)).sum := by
    unfold Lengths.others
    rw [without_filter]
    exact congrArg List.sum (without_map i _ fun k => (A.lose k : Int))
  show (A.close i q).others (without i m.1) j ≤ if i ∈ m.1 then m.2 - q else m.2
  rw [sum]
  by_cases hi : i ∈ m.1
  · rw [case_yes hi]
    have := fair.single sets hm hi hj j.2
    unfold Lengths.others at this
    omega
  · rw [case_no hi, filter_out fun h => hi (List.mem_filter.mp h).1]
    exact fair m hm j.1 hj

/-- The same node, seen from a start whose gaps are longer by `e i` periods. -/
@[expose] def Lengths.longer (A : Lengths G) (e : G → Nat) : Lengths G where
  lose i := A.lose i + e i
  by_ := A.by_
  limits := A.limits.map fun l => (l.1, l.2 + (l.1.map fun i => (e i : Int)).sum)

omit [DecidableEq G] in
theorem longer_sets (A : Lengths G) (sets : A.Sets) (e : G → Nat) : (A.longer e).Sets := by
  intro l hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  exact sets m hm

/-- The number `d i`: the largest of 0 and of what the other gaps of a common limit with `i` may lose
beyond this limit. -/
@[expose] def Lengths.need (A : Lengths G) (i : G) : Int :=
  ((A.limits.filter fun l => decide (i ∈ l.1)).map fun l => A.others l.1 i - l.2).foldr max 0

end

theorem le_foldr_max {m : Int} {L : List Int} (h : m ∈ L) : m ≤ L.foldr max 0 := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons a L ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with e | h
    · rw [e]; exact Int.le_max_left ..
    · exact Int.le_trans (ih h) (Int.le_max_right ..)

public section

omit [DecidableEq G] in
/-- A longer start of a node stands for the same starts: what a gap loses is counted from the longer
length. -/
theorem longer_has (A : Lengths G) (e : G → Nat) (steps : ∀ i, A.by_ i ∣ e i) (x : G → Int) :
    (A.longer e).Has (fun i => x i + e i) ↔ A.Has x := by
  have one : ∀ i, (x i + e i ≤ ((A.lose i + e i : Nat) : Int) ∧ (A.by_ i : Int) ∣ x i + e i) ↔
      (x i ≤ A.lose i ∧ (A.by_ i : Int) ∣ x i) := by
    intro i
    have := Int.dvd_add_left (a := (A.by_ i : Int)) (b := x i) (Int.ofNat_dvd.mpr (steps i))
    rw [this, Int.natCast_add]
    exact and_congr_left' (by omega)
  constructor
  · intro h
    refine ⟨fun i => (one i).mp (h.1 i), fun l hl => ?_⟩
    have := h.2 _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    simp only [sum_add] at this
    omega
  · intro h
    refine ⟨fun i => (one i).mpr (h.1 i), fun l hl => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
    have := h.2 m hm
    simp only [sum_add]
    omega

/-- **Fair limits, part 2.** If each gap `i` of the start is made longer by a multiple of `u i` that is
at least `d i`, the node stands for the same starts and is fair. -/
theorem fair_longer (A : Lengths G) (sets : A.Sets) (e : G → Nat) (steps : ∀ i, A.by_ i ∣ e i)
    (enough : ∀ i, A.need i ≤ e i) :
    (A.longer e).Fair ∧ ∀ x, (A.longer e).Has (fun i => x i + e i) ↔ A.Has x := by
  refine ⟨fun l hl i hi => ?_, longer_has A e steps⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
  have hi : i ∈ m.1 := hi
  have most : A.others m.1 i - m.2 ≤ A.need i :=
    le_foldr_max (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, decide_eq_true hi⟩, rfl⟩)
  have := enough i
  have sum : (A.longer e).others m.1 i = A.others m.1 i +
      ((m.1.filter fun j => decide (j ≠ i)).map fun j => (e j : Int)).sum := by
    unfold Lengths.others
    rw [← sum_add]
    exact congrArg List.sum (List.map_congr_left fun j _ => Int.natCast_add _ _)
  show (A.longer e).others m.1 i ≤ m.2 + (m.1.map fun j => (e j : Int)).sum
  rw [sum, sum_apart (sets m hm).1 hi]
  omega

end

end AntSurgery
