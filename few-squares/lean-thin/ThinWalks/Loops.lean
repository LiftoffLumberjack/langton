module

public import ThinWalks.Defs
public import ThinWalks.Visits
public import ThinWalks.Lines
public import ThinWalks.Removal
import ThinWalks.CutProof
import ThinWalks.Gaps
import ThinWalks.Walk

/-!
# A thin walk repeats itself in the end

A thin walk leaves the neighbourhood of the black squares after a known number of steps. Far outside
there are two lines with the same list of crossings, and no black square lies between them or behind
them. If the strip between them is taken out, then the start does not change at all, so the shorter walk
is a part of the same walk. The two times are compared, and from the first one on the walk repeats
itself, each time moved along one of the two axes.
-/

public section

namespace ThinWalks

namespace Loops

open CutProof Removal Pumping Walk Visits Lines

/-! ## A walk that repeats itself once does so for ever -/

theorem plus_comm (a b : Square) : plus a b = plus b a := by
  apply Prod.ext <;> simp only [plus] <;> omega

theorem plus_swap (a b c : Square) : plus (plus a b) c = plus (plus a c) b := by
  apply Prod.ext <;> simp only [plus] <;> omega

theorem plus_cancel {a b v : Square} : plus a v = plus b v ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [plus] at h1 h2
    apply Prod.ext <;> omega
  · rintro rfl; rfl

/-- `H` is a set of squares that contains with a square also the moved one. -/
theorem loop {a : World} {s c : Nat} {v : Square} (H : Square → Prop) (some : 0 < c)
    (move : ∀ z, H z → H (plus z v)) (pos : (run (s + c) a).pos = plus (run s a).pos v)
    (dir : (run (s + c) a).dir = (run s a).dir)
    (ink : ∀ z, H z → (run (s + c) a).black (plus z v) = (run s a).black z)
    (inside : ∀ n, s ≤ n → n < s + c → H (run n a).pos) : Cycle a s c v := by
  have all : ∀ m, ((run (s + m + c) a).pos = plus (run (s + m) a).pos v ∧
      (run (s + m + c) a).dir = (run (s + m) a).dir ∧
      ∀ z, H z → (run (s + m + c) a).black (plus z v) = (run (s + m) a).black z) ∧ H (run (s + m) a).pos := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      match m with
      | 0 => exact ⟨⟨pos, dir, ink⟩, inside s (Nat.le_refl _) (by omega)⟩
      | m + 1 =>
        obtain ⟨⟨p, d, b⟩, h⟩ := ih m (Nat.lt_succ_self _)
        have same : reads a (s + m + c) = reads a (s + m) := by
          unfold reads
          rw [p]
          exact b _ h
        have e : s + (m + 1) + c = s + m + c + 1 := by omega
        refine ⟨?_, ?_⟩
        · rw [e, ← Nat.add_assoc]
          have d' : (run (s + m + c + 1) a).dir = (run (s + m + 1) a).dir := by
            rw [dir_succ, dir_succ, same, d]
          refine ⟨?_, d', fun z hz => ?_⟩
          · rw [pos_succ, pos_succ, d', p, plus_swap]
          · rw [black_succ, black_succ, p, b z hz]
            by_cases x : z = (run (s + m) a).pos
            · rw [case_yes x, case_yes (plus_cancel.mpr x)]
            · rw [case_no x, case_no fun y => x (plus_cancel.mp y)]
        · by_cases early : m + 1 < c
          · exact inside _ (Nat.le_add_right _ _) (by omega)
          · obtain ⟨⟨p', _, _⟩, h'⟩ := ih (m + 1 - c) (by omega)
            have e' : s + (m + 1 - c) + c = s + (m + 1) := by omega
            rw [e'] at p'
            rw [p']
            exact move _ h'
  intro n hn
  have := all (n - s)
  rw [show s + (n - s) = n by omega] at this
  exact ⟨this.1.1, this.1.2.1⟩

/-! ## The strip outside of all black squares -/

/-- The value changes by one in every step. -/
theorem slowly (a : World) (u : Axis) (n i : Nat) : u.value (run n a).pos - i ≤ u.value (run (n + i) a).pos ∧
    u.value (run (n + i) a).pos ≤ u.value (run n a).pos + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [← Nat.add_assoc, pos_succ, value_plus]
    rcases value_unit u (run (n + i + 1) a).dir with h | h <;> rw [h] <;> omega

/-- All black squares lie on the side of the ant, and the ant is on the other side of the strip in the
last `N` steps before `t`. -/
structure Beyond (S : List Square) (u : Axis) (w : Int) (k : Nat) (i : Int) (t N : Nat) : Prop where
  side : (i = 0 ∧ (∀ z ∈ S, u.value z < w) ∧
      ∀ n, n ≤ t → t ≤ n + N → w + 2 * k ≤ u.value (run n (start S)).pos) ∨
    (i = k ∧ (∀ z ∈ S, w + 2 * k ≤ u.value z) ∧ ∀ n, n ≤ t → t ≤ n + N → u.value (run n (start S)).pos < w)

theorem removed_same {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int} {t N : Nat} (wide : 0 < k)
    (b : Beyond S u w k i t N) : removed S u w k i = S := by
  unfold removed
  have : ∀ z ∈ S, plus (along u (part u w k i z)) z = id z := by
    intro z hz
    have : part u w k i z = 0 := by
      unfold part
      rcases b.side with ⟨rfl, h, _⟩ | ⟨rfl, h, _⟩ <;> have := h z hz
      · rw [case_yes this]
      · rw [case_no (by omega)]; omega
    rw [this, along_zero, plus_comm, plus_zero]
    rfl
  rw [List.map_congr_left this, List.map_id]

/-- The shorter walk is a part of the same walk, so the walk repeats itself. -/
theorem cycle_beyond {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int} {t N : Nat}
    (s : Strip S u w k i) (b : Beyond S u w k i t N)
    (same : list (start S) u w t = list (start S) u (w + 2 * k) t)
    (few : between (start S) u w (2 * k) t ≤ N) :
    ∃ T c j, T + c = t ∧ 0 < c ∧ j ≠ 0 ∧ Cycle (start S) T c (along u j) := by
  have wide := s.wide
  obtain ⟨t', r⟩ := report s t same
  have count := report_steps s r fun _ => true
  have fin := r.finish
  rw [removed_start s, removed_same wide b] at fin
  rw [removed_same wide b, List.filter_eq_self.mpr (fun _ _ => rfl), length_path] at count
  -- the number of steps that are lost
  have lost : t' + between (start S) u w (2 * k) t = t := by
    have a := count_parts (fun e => out u w k e && true)
      (fun e => decide (w ≤ u.value e.src ∧ u.value e.src < w + (2 * k : Nat))) (fun _ => true) (path t (start S)) (by
        intro e _
        unfold out
        constructor
        · rw [Bool.eq_iff_iff]; simp; omega
        · rw [Bool.eq_false_iff]; simp; omega)
    rw [← count, List.filter_eq_self.mpr (fun _ _ => rfl), length_path] at a
    have c : ((path t (start S)).filter fun e => decide (w ≤ u.value e.src ∧ u.value e.src < w + (2 * k : Nat))).length =
        between (start S) u w (2 * k) t := by
      rw [path_eq, List.filter_map, List.length_map]
      rfl
    omega
  have move := shifted_run (along u i) (start S) t
  have move' := shifted_run (along u (i - k)) (start S) t
  rw [move, move'] at fin
  rcases b.side with ⟨rfl, _, late⟩ | ⟨rfl, _, late⟩
  · -- the ant is above the strip
    have here := late t (Nat.le_refl _) (by omega)
    have no : ¬below u (w + 2 * 0) (moved (along u 0) (run t (start S))).pos = true := by
      show ¬decide (u.value (plus (along u 0) (run t (start S)).pos) < w + 2 * 0) = true
      rw [value_along, decide_eq_true_eq]
      omega
    have pos : (run t (start S)).pos = plus (run t' (start S)).pos (along u k) := by
      rw [fin]
      show _ = plus (Pose.pos (if _ then _ else _)) _
      rw [case_no no]
      show _ = plus (plus (along u (0 - k)) (run t (start S)).pos) (along u k)
      rw [plus_comm, Int.zero_sub, ← opp_along, cancelB]
    have dir : (run t (start S)).dir = (run t' (start S)).dir := by
      rw [fin]
      show _ = Pose.dir (if _ then _ else _)
      rw [case_no no]
      rfl
    have ink : ∀ z, w ≤ u.value z → (run t (start S)).black (plus z (along u k)) = (run t' (start S)).black z := by
      intro z hz
      rw [fin]
      show _ = if below u (w + 2 * 0) z = true then _ else (run t (start S)).black (plus (opp (along u (0 - k))) z)
      rw [case_no (by show ¬decide _ = true; rw [decide_eq_true_eq]; omega), opp_along, plus_comm]
      congr 2
      congr 1
      omega
    have some : 0 < between (start S) u w (2 * k) t := by
      apply Classical.byContradiction
      intro none
      have : t' = t := by omega
      rw [this] at pos
      have v := congrArg u.value pos
      rw [plus_comm, value_along] at v
      omega
    refine ⟨t', between (start S) u w (2 * k) t, k, lost, some, by omega, ?_⟩
    refine loop (fun z => w ≤ u.value z) some (fun z hz => ?_) (by rw [lost]; exact pos) (by rw [lost]; exact dir)
      (by rw [lost]; exact ink) (fun n h1 h2 => ?_)
    · show w ≤ u.value (plus z (along u k))
      rw [plus_comm, value_along]
      omega
    · have := late n (by omega) (by omega)
      omega
  · -- the ant is below the strip
    have here := late t (Nat.le_refl _) (by omega)
    have yes : below u (w + 2 * k) (moved (along u k) (run t (start S))).pos = true := by
      show decide (u.value (plus (along u k) (run t (start S)).pos) < w + 2 * k) = true
      rw [value_along, decide_eq_true_eq]
      omega
    have pos : (run t (start S)).pos = plus (run t' (start S)).pos (along u (-k)) := by
      rw [fin]
      show _ = plus (Pose.pos (if _ then _ else _)) _
      rw [case_yes yes]
      show _ = plus (plus (along u k) (run t (start S)).pos) (along u (-k))
      rw [plus_comm, ← opp_along, cancelA]
    have dir : (run t (start S)).dir = (run t' (start S)).dir := by
      rw [fin]
      show _ = Pose.dir (if _ then _ else _)
      rw [case_yes yes]
      rfl
    have ink : ∀ z, u.value z < w + 2 * k →
        (run t (start S)).black (plus z (along u (-k))) = (run t' (start S)).black z := by
      intro z hz
      rw [fin]
      show _ = if below u (w + 2 * k) z = true then (run t (start S)).black (plus (opp (along u k)) z) else _
      rw [case_yes (by show decide _ = true; rw [decide_eq_true_eq]; omega), opp_along, plus_comm]
    have some : 0 < between (start S) u w (2 * k) t := by
      apply Classical.byContradiction
      intro none
      have : t' = t := by omega
      rw [this] at pos
      have v := congrArg u.value pos
      rw [plus_comm, value_along] at v
      omega
    refine ⟨t', between (start S) u w (2 * k) t, -k, lost, some, by omega, ?_⟩
    refine loop (fun z => u.value z < w + 2 * k) some (fun z hz => ?_) (by rw [lost]; exact pos)
      (by rw [lost]; exact dir) (by rw [lost]; exact ink) (fun n h1 h2 => ?_)
    · show u.value (plus z (along u (-k))) < w + 2 * k
      rw [plus_comm, value_along]
      omega
    · have := late n (by omega) (by omega)
      show u.value _ < _
      omega

/-! ## Far outside such a strip exists -/

theorem cycle_far {S : List Square} {r t : Nat} (thin : ThinTo r (start S) t) (u : Axis) (lo hi : Int)
    (box : ∀ c, Occupied S u c → lo ≤ c ∧ c ≤ hi)
    (far : hi + margin r < u.value (run t (start S)).pos ∨ u.value (run t (start S)).pos < lo - margin r) :
    ∃ T c j, T + c = t ∧ 0 < c ∧ j ≠ 0 ∧ Cycle (start S) T c (along u j) := by
  have zero := box 0 (Or.inl rfl)
  have near : ∀ n, n ≤ t → t ≤ n + room r * often r →
      u.value (run t (start S)).pos ≤ u.value (run n (start S)).pos + (room r * often r : Nat) ∧
      u.value (run n (start S)).pos ≤ u.value (run t (start S)).pos + (room r * often r : Nat) := by
    intro n h1 h2
    have := slowly (start S) u n (t - n)
    rw [show n + (t - n) = t by omega] at this
    omega
  unfold margin at far
  rcases far with far | far
  · obtain ⟨w, k, pos, h1, h2, same, few⟩ := equal_lines thin u (p := hi) (q := hi + room r) (Int.le_refl _)
    have s : Strip S u w k 0 := ⟨pos, fun c hc => by have := box c hc; omega, Or.inl ⟨by omega, rfl⟩⟩
    have le : 2 * k * often r ≤ room r * often r := Nat.mul_le_mul_right _ (by omega)
    refine cycle_beyond (N := room r * often r) s ⟨Or.inl ⟨rfl, fun z hz => ?_, fun n a b => ?_⟩⟩ same
      (Nat.le_trans few le)
    · have := box _ (Or.inr ⟨z, hz, rfl⟩); omega
    · have := near n a b; omega
  · obtain ⟨w, k, pos, h1, h2, same, few⟩ := equal_lines thin u (p := lo - room r) (q := lo) (by omega)
    have s : Strip S u w k k := ⟨pos, fun c hc => by have := box c hc; omega, Or.inr ⟨by omega, rfl⟩⟩
    have le : 2 * k * often r ≤ room r * often r := Nat.mul_le_mul_right _ (by omega)
    refine cycle_beyond (N := room r * often r) s ⟨Or.inr ⟨rfl, fun z hz => ?_, fun n a b => ?_⟩⟩ same
      (Nat.le_trans few le)
    · have := box _ (Or.inr ⟨z, hz, rfl⟩); omega
    · have := near n a b; omega

/-! ## The deadline -/

/-- The integers from `a` to `a'`. -/
def span (a a' : Int) : List Int := (List.range (a' - a + 1).toNat).map fun j : Nat => a + j

theorem mem_span {a a' c : Int} (h : a ≤ c) (h' : c ≤ a') : c ∈ span a a' :=
  List.mem_map.mpr ⟨(c - a).toNat, by rw [List.mem_range]; omega, by omega⟩

/-- A thin walk stays only for a known time in a rectangle. -/
theorem stay {S : List Square} {r t : Nat} (thin : ThinTo r (start S) t) (a a' b b' : Int) (N : Nat)
    (size : (a' - a + 1) + (b' - b + 1) ≤ N) (ha : a ≤ a' + 1) (hb : b ≤ b' + 1)
    (box : ∀ n, n < t → (a ≤ Axis.sum.value (run n (start S)).pos ∧ Axis.sum.value (run n (start S)).pos ≤ a') ∧
      (b ≤ Axis.diff.value (run n (start S)).pos ∧ Axis.diff.value (run n (start S)).pos ≤ b')) :
    t ≤ r * N * most r := by
  obtain ⟨X, Y, lenX, lenY, all⟩ := cover thin .sum
  have count := count_pairs (start S) .sum t (most r) (fun _ => True)
    ((X.flatMap fun x => (span b b').map fun y => (x, y)) ++ Y.flatMap fun y => (span a a').map fun x => (x, y))
    (fun n hn _ => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := box n hn
      rw [List.mem_append]
      rcases all _ ⟨n, hn, rfl⟩ with h | h
      · exact Or.inl (List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr ⟨_, mem_span h3 h4, rfl⟩⟩)
      · exact Or.inr (List.mem_flatMap.mpr ⟨_, h, List.mem_map.mpr ⟨_, mem_span h1 h2, rfl⟩⟩))
    (fun z _ => Nat.le_of_lt (visits_most thin z))
  rw [List.filter_eq_self.mpr (fun _ _ => by simp), List.length_range] at count
  refine Nat.le_trans count (Nat.mul_le_mul_right _ ?_)
  rw [List.length_append]
  have x := flat_length (fun x : Int => (span b b').map fun y => (x, y)) (b' - b + 1).toNat X
    (fun _ _ => by simp [span])
  have y := flat_length (fun y : Int => (span a a').map fun x => (x, y)) (a' - a + 1).toNat Y
    (fun _ _ => by simp [span])
  have x' := Nat.mul_le_mul_right (b' - b + 1).toNat lenX
  have y' := Nat.mul_le_mul_right (a' - a + 1).toNat lenY
  have : r * (b' - b + 1).toNat + r * (a' - a + 1).toNat ≤ r * N := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-- **A walk that is thin up to the deadline repeats itself for ever.** -/
theorem cycle_of_thin {S : List Square} {r L : Nat} (e : Extent S L)
    (thin : ThinTo r (start S) (deadline r L)) :
    ∃ T c v, T + c ≤ deadline r L ∧ 0 < c ∧ (∃ u j, j ≠ 0 ∧ v = along u j) ∧ Cycle (start S) T c v := by
  obtain ⟨a, a', b, b', ha, hb, size⟩ := e
  have za := ha 0 (Or.inl rfl)
  have zb := hb 0 (Or.inl rfl)
  have shorter : ∀ n, n < deadline r L → ThinTo r (start S) n := fun n hn M apart left =>
    thin M apart fun z hz => by
      obtain ⟨m, hm, h⟩ := left z hz
      exact ⟨m, by omega, h⟩
  apply Classical.byContradiction
  intro no
  have := stay thin (a - margin r) (a' + margin r) (b - margin r) (b' + margin r) (L + 4 * margin r + 2)
    (by omega) (by omega) (by omega) (fun n hn => by
      apply Classical.byContradiction
      intro away
      have use : ∀ u lo hi, (∀ c, Occupied S u c → lo ≤ c ∧ c ≤ hi) →
          ¬(hi + margin r < u.value (run n (start S)).pos ∨ u.value (run n (start S)).pos < lo - margin r) := by
        intro u lo hi box far
        obtain ⟨T, c, j, h1, h2, h3, h4⟩ := cycle_far (shorter n hn) u lo hi box far
        exact no ⟨T, c, _, by omega, h2, ⟨u, j, h3, rfl⟩, h4⟩
      have x := use .sum a a' ha
      have y := use .diff b b' hb
      omega)
  unfold deadline at this
  omega

/-! ## A walk that repeats itself is thin -/

/-- Few lines that carry all squares give a thin walk. -/
theorem thin_of_cover {a : World} {t : Nat} (u : Axis) (X Y : List Int)
    (all : ∀ z, Left a t z → u.value z ∈ X ∨ u.other.value z ∈ Y) : ThinTo (X.length + Y.length) a t := by
  intro L apart left
  have parts := split_length (fun z => decide (u.value z ∈ X)) L
  have sub : ∀ (v : Axis) (P : Square → Bool), ((L.filter P).map v.value).Nodup := fun v P =>
    (apart_on apart v).sublist (List.filter_sublist.map _)
  have x := nodup_le (sub u fun z => decide (u.value z ∈ X)) (m := X) fun c hc => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    exact of_decide_eq_true (List.mem_filter.mp hz).2
  have y := nodup_le (sub u.other fun z => !decide (u.value z ∈ X)) (m := Y) fun c hc => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    obtain ⟨hz, no⟩ := List.mem_filter.mp hz
    exact (all z (left z hz)).resolve_left (by simpa using no)
  rw [List.length_map] at x y
  omega

theorem cycle_many {a : World} {T c : Nat} {v : Square} (h : Cycle a T c v) (n m : Nat) (hn : T ≤ n) :
    (run (n + m * c) a).pos = plus (run n a).pos (m * v.1, m * v.2) ∧ (run (n + m * c) a).dir = (run n a).dir := by
  induction m with
  | zero => simp [plus]
  | succ m ih =>
    have := h (n + m * c) (by omega)
    rw [Nat.succ_mul, ← Nat.add_assoc, this.1, this.2, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    apply Prod.ext <;> simp only [plus, Int.natCast_succ, Int.add_mul, Int.one_mul] <;> omega

theorem cycle_along {a : World} {T c : Nat} {u : Axis} {j : Int} (h : Cycle a T c (along u j)) (n m : Nat)
    (hn : T ≤ n) : (run (n + m * c) a).pos = plus (along u (m * j)) (run n a).pos := by
  rw [(cycle_many h n m hn).1, plus_comm]
  congr 1
  cases u <;> simp [along, Int.mul_neg]

/-- Every step after `T` is one of the first `c` such steps, some periods later. -/
theorem cycle_phase {a : World} {T c : Nat} {u : Axis} {j : Int} (h : Cycle a T c (along u j)) {n : Nat}
    (hn : T ≤ n) : (run n a).pos = plus (along u (((n - T) / c : Nat) * j)) (run (T + (n - T) % c) a).pos := by
  have m := cycle_along h (T + (n - T) % c) ((n - T) / c) (Nat.le_add_right _ _)
  have e : T + (n - T) % c + (n - T) / c * c = n := by
    have := Nat.mod_add_div (n - T) c
    rw [Nat.mul_comm] at this
    omega
  rwa [e] at m

theorem thin_of_cycle {a : World} {T c : Nat} {u : Axis} {j : Int} (some : 0 < c) (h : Cycle a T c (along u j))
    (t : Nat) : ThinTo (T + c) a t := by
  have := thin_of_cover (a := a) (t := t) u ((List.range T).map fun n => u.value (run n a).pos)
    ((List.range c).map fun n => u.other.value (run (T + n) a).pos) (fun z hz => by
      obtain ⟨n, _, rfl⟩ := hz
      by_cases early : n < T
      · exact Or.inl (List.mem_map.mpr ⟨n, List.mem_range.mpr early, rfl⟩)
      · refine Or.inr (List.mem_map.mpr ⟨(n - T) % c, List.mem_range.mpr (Nat.mod_lt _ some), ?_⟩)
        rw [cycle_phase h (Nat.le_of_not_lt early), other_along])
  rwa [List.length_map, List.length_map, List.length_range, List.length_range] at this

end Loops

open Loops in
/-- **Every thin walk repeats itself in the end.** If a walk is `r`-thin for some `r`, then there are `T` and
`c > 0` such that from step `T` on every `c` steps are the same `c` steps again, moved by a vector
`(j, j)` or `(j, -j)` with `j ≠ 0`. -/
theorem thin_repeats (S : List Square) (r : Nat) (thin : Thin r S) :
    ∃ T c j, 0 < c ∧ j ≠ 0 ∧ (Cycle (start S) T c (j, j) ∨ Cycle (start S) T c (j, -j)) := by
  have ends : ∀ u, ∃ a a' : Int, ∀ c, Occupied S u c → a ≤ c ∧ c ≤ a' := by
    intro u
    obtain ⟨a, _, low⟩ := Gaps.least (0 :: S.map u.value) (by simp)
    obtain ⟨a', _, high⟩ := Gaps.greatest (0 :: S.map u.value) (by simp)
    have mem : ∀ c, Occupied S u c → c ∈ 0 :: S.map u.value := by
      intro c hc
      rw [List.mem_cons, List.mem_map]
      exact hc
    exact ⟨a, a', fun c hc => ⟨low c (mem c hc), high c (mem c hc)⟩⟩
  obtain ⟨a, a', ha⟩ := ends .sum
  obtain ⟨b, b', hb⟩ := ends .diff
  obtain ⟨T, c, v, _, pos, ⟨u, j, nz, rfl⟩, h⟩ := cycle_of_thin
    (L := ((a' - a) + (b' - b)).toNat) ⟨a, a', b, b', ha, hb, by omega⟩ (thin _)
  refine ⟨T, c, j, pos, nz, ?_⟩
  cases u
  · exact Or.inl h
  · exact Or.inr h

/-- **Thin for some `r`, or repeating in the end: this is the same.** -/
theorem thin_iff_repeats (S : List Square) : (∃ r, Thin r S) ↔
    ∃ T c j, 0 < c ∧ j ≠ 0 ∧ (Cycle (start S) T c (j, j) ∨ Cycle (start S) T c (j, -j)) := by
  constructor
  · rintro ⟨r, thin⟩
    exact thin_repeats S r thin
  · rintro ⟨T, c, j, some, _, h | h⟩
    · exact ⟨T + c, Loops.thin_of_cycle (u := .sum) some h⟩
    · exact ⟨T + c, Loops.thin_of_cycle (u := .diff) some h⟩

end ThinWalks
