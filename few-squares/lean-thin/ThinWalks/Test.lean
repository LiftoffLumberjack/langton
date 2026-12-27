module

public import ThinWalks.Defs
public import ThinWalks.Loops
public import ThinWalks.Reduction
public import ThinWalks.Pumping
import ThinWalks.Period
import ThinWalks.Trail
import ThinWalks.Walk

/-!
# A test that always answers

For numbers `K` and `r` the function `test K r` runs through all starts with at most `K` squares in an
explicit window. It follows each walk for an explicit number of steps. It always ends, with yes or
with no, and the theorem `test_iff` says what the answer means for all starts.
-/

namespace ThinWalks.Test

open CutProof Removal Pumping Walk Trail Visits Loops

/-! ## A few laps are enough for the squares -/

theorem apart_middle {L M : List Square} {z y : Square} (u : Axis) (h : Apart (z :: L ++ M))
    (other : u.other.value y = u.other.value z) (new : u.value y ∉ (L ++ M).map u.value) :
    Apart (L ++ y :: M) := by
  refine apart_of fun v => ?_
  have p : ((L ++ y :: M).map v.value).Perm (v.value y :: (L ++ M).map v.value) :=
    (List.perm_middle.map v.value)
  rw [p.nodup_iff, List.nodup_cons]
  have a := apart_on h v
  rw [List.cons_append, List.map_cons, List.nodup_cons] at a
  have : v = u ∨ v = u.other := by cases u <;> cases v <;> simp [Axis.other]
  rcases this with rfl | rfl
  · exact ⟨new, a.2⟩
  · rw [other]; exact a

/-- A square of the periodic part can be replaced by one from the first `r + 1` periods. -/
theorem replace {a : World} {T c r : Nat} {u : Axis} {j : Int} (some : 0 < c) (nz : j ≠ 0)
    (h : Cycle a T c (along u j)) (n : Nat) (X : List Int) (few : X.length ≤ r) (new : u.value (run n a).pos ∉ X) :
    ∃ y, Left a (T + (r + 1) * c) y ∧ u.other.value y = u.other.value (run n a).pos ∧ u.value y ∉ X := by
  by_cases early : n < T + (r + 1) * c
  · exact ⟨_, ⟨n, early, rfl⟩, rfl, new⟩
  have hn : T ≤ n := by omega
  let m := T + (n - T) % c
  let f := fun i : Nat => u.value (run m a).pos + 2 * ((i : Int) * j)
  have free : ∃ i, i < r + 1 ∧ f i ∉ X := by
    apply Classical.byContradiction
    intro no
    have nd : ((List.range (r + 1)).map f).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp fun ne e => ne ?_
      have e : ∀ x y : Nat, f x = f y → x = y := fun x y e => by
        have e : (x : Int) * j = y * j := by simp only [f] at e; omega
        exact Int.ofNat.inj (Int.eq_of_mul_eq_mul_right nz e)
      exact e _ _ (by assumption)
    have := nodup_le nd (m := X) fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact Classical.byContradiction fun h' => no ⟨i, List.mem_range.mp hi, h'⟩
    rw [List.length_map, List.length_range] at this
    omega
  obtain ⟨i, hi, free⟩ := free
  have pos := cycle_along h m i (Nat.le_add_right _ _)
  refine ⟨_, ⟨m + i * c, ?_, rfl⟩, ?_, ?_⟩
  · have x : (n - T) % c < c := Nat.mod_lt _ some
    have y : i * c ≤ r * c := Nat.mul_le_mul_right _ (by omega)
    have z : (r + 1) * c = r * c + c := Nat.succ_mul _ _
    omega
  · rw [pos, other_along, cycle_phase h hn, other_along]
  · rw [pos, value_along]
    exact free

/-- **The first `r + 1` periods show whether the walk is thin.** -/
theorem thin_laps {a : World} {T c r : Nat} {u : Axis} {j : Int} (some : 0 < c) (nz : j ≠ 0)
    (h : Cycle a T c (along u j)) (now : ThinTo r a (T + (r + 1) * c)) (t : Nat) : ThinTo r a t := by
  have move : ∀ L M : List Square, Apart (L ++ M) → (L ++ M).length ≤ r + 1 → (∀ z ∈ L, ∃ n, (run n a).pos = z) →
      (∀ z ∈ M, Left a (T + (r + 1) * c) z) →
      ∃ L', L'.length = (L ++ M).length ∧ Apart L' ∧ ∀ z ∈ L', Left a (T + (r + 1) * c) z := by
    intro L
    induction L with
    | nil => intro M apart _ _ left; exact ⟨M, rfl, apart, left⟩
    | cons z L ih =>
      intro M apart few some' left
      obtain ⟨n, hn⟩ := some' z List.mem_cons_self
      have new : u.value z ∉ (L ++ M).map u.value := by
        have := apart_on apart u
        rw [List.cons_append, List.map_cons, List.nodup_cons] at this
        exact this.1
      obtain ⟨y, h1, h2, h3⟩ := replace (r := r) some nz h n ((L ++ M).map u.value) (by
        rw [List.length_map]
        rw [List.cons_append, List.length_cons] at few
        omega) (by rw [hn]; exact new)
      rw [hn] at h2
      obtain ⟨L', len, rest⟩ := ih (y :: M) (apart_middle u apart h2 h3) (by
        simp only [List.cons_append, List.length_append, List.length_cons] at few ⊢; omega)
        (fun x hx => some' x (List.mem_cons_of_mem _ hx)) (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h1
          · exact left x hx)
      refine ⟨L', ?_, rest⟩
      rw [len]
      simp only [List.cons_append, List.length_append, List.length_cons]
      omega
  intro L apart left
  apply Classical.byContradiction
  intro big
  have len : (L.take (r + 1)).length = r + 1 := by rw [List.length_take]; omega
  obtain ⟨L', len', apart', left'⟩ := move (L.take (r + 1)) [] (apart_of fun v => by
      rw [List.append_nil]
      exact (apart_on apart v).sublist ((List.take_sublist _ _).map _)) (by rw [List.append_nil]; omega)
    (fun z hz => by
      obtain ⟨n, _, e⟩ := left z (List.mem_of_mem_take hz)
      exact ⟨n, e⟩) (fun z hz => absurd hz List.not_mem_nil)
  have := now L' apart' left'
  rw [List.append_nil] at len'
  omega

/-! ## A finite part of the colours is enough for the highway -/

theorem reads_cycle {a : World} {T c : Nat} {v : Square} (h : Cycle a T c v) (n : Nat) (hn : T ≤ n) :
    reads a (n + c) = reads a n := by
  have x := (h (n + 1) (by omega)).2
  rw [show n + 1 + c = n + c + 1 by omega, dir_succ, dir_succ, (h n hn).2] at x
  have key : ∀ (b b' : Bool) (d : Fin 4), turn b d = turn b' d → b = b' := by decide
  exact key _ _ _ x

theorem reads_many {a : World} {T c : Nat} {v : Square} (h : Cycle a T c v) (n m : Nat) (hn : T ≤ n) :
    reads a (n + m * c) = reads a n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, reads_cycle h _ (by omega), ih]

theorem colour_many (n m : Nat) : colour (n + m * 104) = colour n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, colour_add, ih]

theorem highway_cycle {a : World} {T c N : Nat} {v : Square} (some : 0 < c) (h : Cycle a T c v)
    (late : T + c ≤ N) : Highway a ↔
      ∃ T', T' < N ∧ ∀ i, i < 105 * N → reads a (T' + i) = reads (start []) (9977 + i) := by
  constructor
  · rintro ⟨T', road⟩
    have down : ∀ m T', T' ≤ m → (∀ i, reads a (T' + i) = reads (start []) (9977 + i)) →
        ∃ T', T' < N ∧ ∀ i, reads a (T' + i) = reads (start []) (9977 + i) := by
      intro m
      induction m with
      | zero => intro T' h' road; exact ⟨T', by omega, road⟩
      | succ m ih =>
        intro T' h' road
        by_cases early : T' < N
        · exact ⟨T', early, road⟩
        · refine ih (T' - c) (by omega) fun i => ?_
          rw [← road i, ← reads_cycle h (T' - c + i) (by omega)]
          congr 1
          omega
    obtain ⟨T', early, road⟩ := down T' T' (Nat.le_refl _) road
    exact ⟨T', early, fun i _ => road i⟩
  · rintro ⟨T', _, road⟩
    refine ⟨T', fun i => ?_⟩
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases early : i < 105 * N
      · exact road i early
      · have less : 104 * c ≤ 104 * N := Nat.mul_le_mul_left _ (by omega)
        have e := ih (i - 104 * c) (by omega)
        rw [empty_colours] at e ⊢
        have x := reads_many h (T' + (i - 104 * c)) 104 (by omega)
        have y := colour_many (i - 104 * c) c
        rw [show T' + (i - 104 * c) + 104 * c = T' + i by omega] at x
        rw [show i - 104 * c + c * 104 = i by omega] at y
        rw [x, e, y]

/-! ## The programs do what they should -/

theorem lists_mem {μ : Type} (M : List μ) : ∀ n, ∀ l ∈ lists M n, l.length ≤ n ∧ ∀ m ∈ l, m ∈ M := by
  intro n
  induction n with
  | zero =>
    intro l hl
    unfold lists at hl
    rw [List.mem_singleton.mp hl]
    exact ⟨Nat.le_refl _, fun m hm => absurd hm List.not_mem_nil⟩
  | succ n ih =>
    intro l hl
    unfold lists at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨Nat.zero_le _, fun m hm => absurd hm List.not_mem_nil⟩
    · obtain ⟨m', hm', hl⟩ := List.mem_flatMap.mp hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      refine ⟨Nat.succ_le_succ (ih l' hl').1, fun m hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hm'
      · exact (ih l' hl').2 m hm

theorem thinCheck_iff (r : Nat) (S : List Square) (t : Nat) : thinCheck r S t = true ↔ ThinTo r (start S) t := by
  have mem : ∀ z, z ∈ leftSquares S t ↔ Left (start S) t z := by
    intro z
    unfold leftSquares Left
    rw [List.mem_map]
    constructor
    · rintro ⟨n, hn, e⟩; exact ⟨n, List.mem_range.mp hn, e⟩
    · rintro ⟨n, hn, e⟩; exact ⟨n, List.mem_range.mpr hn, e⟩
  unfold thinCheck
  rw [List.all_eq_true]
  constructor
  · intro all L apart left
    apply Classical.byContradiction
    intro big
    have sub : ∀ v : Axis, ((L.take (r + 1)).map v.value).Nodup := fun v =>
      (apart_on apart v).sublist ((List.take_sublist _ _).map _)
    have := all (L.take (r + 1)) (mem_lists _ _ _ (List.length_take_le _ _) fun z hz =>
      (mem z).mpr (left z (List.mem_of_mem_take hz)))
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, List.length_take] at this
    rcases this with h | h
    · exact h (apart_of sub)
    · omega
  · intro thin L hL
    rw [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases apart : Apart L
    · refine Or.inr (thin L apart fun z hz => (mem z).mp ?_)
      exact (lists_mem _ _ L hL).2 z hz
    · exact Or.inl apart

theorem highwayCheck_iff (S : List Square) (N : Nat) : highwayCheck S N = true ↔
    ∃ T, T < N ∧ ∀ i, i < 105 * N → reads (start S) (T + i) = reads (start []) (9977 + i) := by
  unfold highwayCheck
  rw [List.any_eq_true]
  constructor
  · rintro ⟨T, hT, all⟩
    exact ⟨T, List.mem_range.mp hT, fun i hi => beq_iff_eq.mp (List.all_eq_true.mp all i (List.mem_range.mpr hi))⟩
  · rintro ⟨T, hT, all⟩
    exact ⟨T, List.mem_range.mpr hT, List.all_eq_true.mpr fun i hi =>
      beq_iff_eq.mpr (all i (List.mem_range.mp hi))⟩

/-- **One start.** The first `(r + 1) deadline r L` steps decide both questions. -/
theorem one_start {S : List Square} {r L N : Nat} (e : Extent S L) (late : (r + 1) * deadline r L ≤ N) :
    (thinCheck r S N = true ↔ Thin r S) ∧
      ((thinCheck r S N && highwayCheck S N) = true ↔ Thin r S ∧ Highway (start S)) := by
  have less : ∀ s, s ≤ N → ThinTo r (start S) N → ThinTo r (start S) s := fun s hs thin M apart left =>
    thin M apart fun z hz => by
      obtain ⟨m, hm, h⟩ := left z hz
      exact ⟨m, by omega, h⟩
  have one : (r + 1) * deadline r L = r * deadline r L + deadline r L := Nat.succ_mul _ _
  have cycle : ThinTo r (start S) N → ∃ T c u j, T + (r + 1) * c ≤ N ∧ T + c ≤ N ∧ 0 < c ∧ j ≠ 0 ∧
      Cycle (start S) T c (along u j) := by
    intro thin
    obtain ⟨T, c, v, h1, h2, ⟨u, j, h3, rfl⟩, h4⟩ := cycle_of_thin e (less _ (by omega) thin)
    have x : r * c ≤ r * deadline r L := Nat.mul_le_mul_left _ (by omega)
    have y : (r + 1) * c = r * c + c := Nat.succ_mul _ _
    exact ⟨T, c, u, j, by omega, by omega, h2, h3, h4⟩
  have first : thinCheck r S N = true ↔ Thin r S := by
    rw [thinCheck_iff]
    constructor
    · intro thin
      obtain ⟨T, c, u, j, h1, _, h2, h3, h4⟩ := cycle thin
      exact fun t => thin_laps h2 h3 h4 (less _ h1 thin) t
    · exact fun thin => thin N
  refine ⟨first, ?_⟩
  rw [Bool.and_eq_true, first, highwayCheck_iff]
  constructor
  · rintro ⟨thin, high⟩
    obtain ⟨T, c, u, j, _, h1, h2, _, h4⟩ := cycle (thin N)
    exact ⟨thin, (highway_cycle h2 h4 h1).mpr high⟩
  · rintro ⟨thin, high⟩
    obtain ⟨T, c, u, j, _, h1, h2, _, h4⟩ := cycle (thin N)
    exact ⟨thin, (highway_cycle h2 h4 h1).mp high⟩

/-! ## The window -/

theorem mem_squares {L : Nat} {z : Square} : z ∈ squares L ↔ z.1.natAbs ≤ L ∧ z.2.natAbs ≤ L := by
  unfold squares
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
    have := List.mem_range.mp hi
    have := List.mem_range.mp hj
    constructor <;> simp only <;> omega
  · rintro ⟨h1, h2⟩
    refine ⟨(z.1 + L).toNat, by rw [List.mem_range]; omega, ?_⟩
    rw [List.mem_map]
    refine ⟨(z.2 + L).toNat, by rw [List.mem_range]; omega, ?_⟩
    apply Prod.ext <;> simp only <;> omega

theorem extent_squares {S : List Square} {L : Nat} (h : ∀ z ∈ S, z ∈ squares L) : Extent S (8 * L) := by
  refine ⟨-(2 * L), 2 * L, -(2 * L), 2 * L, ?_, ?_, by omega⟩ <;>
  · rintro c (rfl | ⟨z, hz, rfl⟩)
    · omega
    · have := mem_squares.mp (h z hz)
      simp only [Axis.value]
      omega

theorem squares_extent {S : List Square} {L : Nat} (e : Extent S L) : ∀ z ∈ S, z ∈ squares L := by
  obtain ⟨a, a', b, b', ha, hb, le⟩ := e
  intro z hz
  have a0 := ha 0 (Or.inl rfl)
  have b0 := hb 0 (Or.inl rfl)
  have az := ha _ (Or.inr ⟨z, hz, rfl⟩)
  have bz := hb _ (Or.inr ⟨z, hz, rfl⟩)
  simp only [Axis.value] at az bz
  exact mem_squares.mpr (by omega)

theorem in_window {S : List Square} {L K : Nat} (h : S ∈ lists (squares L) K) :
    S.length ≤ K ∧ Extent S (8 * L) :=
  ⟨(lists_mem _ _ S h).1, extent_squares (lists_mem _ _ S h).2⟩

/-! ## The highway is thin -/

theorem cycle_of_highway {a : World} (h : Highway a) : ∃ T u j, j ≠ 0 ∧ Cycle a T 104 (along u j) := by
  obtain ⟨T, road⟩ := h
  have turns : ∀ i, reads a (T + i) = colour (0 + i) := fun i => by rw [road, empty_colours, Nat.zero_add]
  obtain ⟨h, head⟩ := trail_dir 0 (run T a).dir
  have both : ∀ i, (run (T + i + 104) a).pos = plus (run (T + i) a).pos (drift h) ∧
      (run (T + i + 104) a).dir = (run (T + i) a).dir := by
    intro i
    have x := follow a T 0 (i + 104) h head (fun j _ => turns j) (i + 104) (Nat.le_refl _)
    have y := follow a T 0 (i + 104) h head (fun j _ => turns j) i (by omega)
    rw [← Nat.add_assoc 0 i 104, trail_add] at x
    simp only [plus] at x
    rw [Nat.add_assoc]
    refine ⟨?_, x.2.2.trans y.2.2.symm⟩
    apply Prod.ext <;> simp only [plus] <;> omega
  have drifts : ∃ u j, j ≠ 0 ∧ drift h = along u j := by
    match h with
    | 0 => exact ⟨.diff, -2, by decide, rfl⟩
    | 1 => exact ⟨.sum, 2, by decide, rfl⟩
    | 2 => exact ⟨.diff, 2, by decide, rfl⟩
    | 3 => exact ⟨.sum, -2, by decide, rfl⟩
  obtain ⟨u, j, nz, e⟩ := drifts
  refine ⟨T, u, j, nz, fun n hn => ?_⟩
  have := both (n - T)
  rwa [show T + (n - T) = n by omega, e] at this

end ThinWalks.Test

public section

namespace ThinWalks

open Test Visits

/-- **The question for all starts, answered by a test that always ends.** For all numbers `K` and `r`:
`test K r` answers `true` if and only if every start with at most `K` black squares has an `r`-thin walk
that ends on the highway. -/
theorem test_iff (K r : Nat) :
    test K r = true ↔ ∀ S : List Square, S.length ≤ K → Thin r S ∧ Highway (start S) := by
  unfold test
  rw [List.all_eq_true]
  constructor
  · intro all
    refine thin_reduction K r fun S few small => ?_
    have mem := Pumping.mem_lists _ K S few (squares_extent small)
    exact (one_start (in_window mem).2 (Nat.le_refl _)).2.mp (all S mem)
  · intro all S mem
    exact (one_start (in_window mem).2 (Nat.le_refl _)).2.mpr (all S (in_window mem).1)

/-- If the test answers `true` for some `r`, then the ant ends on the highway from every start with at
most `K` black squares. -/
theorem highway_of_test (K r : Nat) (yes : test K r = true) (S : List Square) (few : S.length ≤ K) :
    Highway (start S) := ((test_iff K r).mp yes S few).2

/-- Every walk that ends on the highway is thin for some number. -/
theorem thin_of_highway (S : List Square) (h : Highway (start S)) : ∃ r, Thin r S := by
  obtain ⟨T, u, j, _, c⟩ := cycle_of_highway h
  exact ⟨T + 104, Loops.thin_of_cycle (by omega) c⟩

/-- **The three cases.** For every number `K` of squares: some start with at most `K` squares never ends
on the highway, or the test answers `true` for some `r`, or all of these starts end on the highway and no
number `r` is enough for all of them. -/
theorem test_cases (K : Nat) :
    (∃ S : List Square, S.length ≤ K ∧ ¬Highway (start S)) ∨ (∃ r, test K r = true) ∨
    ((∀ S : List Square, S.length ≤ K → Highway (start S)) ∧
      ∀ r, ∃ S : List Square, S.length ≤ K ∧ ¬Thin r S) := by
  by_cases bad : ∃ S : List Square, S.length ≤ K ∧ ¬Highway (start S)
  · exact Or.inl bad
  have all : ∀ S : List Square, S.length ≤ K → Highway (start S) := fun S hS =>
    Classical.byContradiction fun h => bad ⟨S, hS, h⟩
  by_cases one : ∃ r, test K r = true
  · exact Or.inr (Or.inl one)
  refine Or.inr (Or.inr ⟨all, fun r => Classical.byContradiction fun no => one ⟨r, ?_⟩⟩)
  exact (test_iff K r).mpr fun S hS => ⟨Classical.byContradiction fun h => no ⟨S, hS, h⟩, all S hS⟩

/-- For the empty grid the test answers `true` for some `r`. -/
theorem test_empty : ∃ r, test 0 r = true := by
  obtain ⟨r, thin⟩ := thin_of_highway [] ⟨9977, fun _ => rfl⟩
  refine ⟨r, (test_iff 0 r).mpr fun S hS => ?_⟩
  rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hS)]
  exact ⟨thin, 9977, fun _ => rfl⟩

/-- For `r = 0` it always answers `false`. -/
theorem test_zero (K : Nat) : test K 0 = false := by
  rw [Bool.eq_false_iff]
  intro yes
  have := ((test_iff K 0).mp yes [] (Nat.zero_le _)).1 1 [(0, 0)] (apart_of fun u => by simp)
    fun z hz => ⟨0, by omega, (List.mem_singleton.mp hz).symm⟩
  exact absurd this (by simp)

end ThinWalks
