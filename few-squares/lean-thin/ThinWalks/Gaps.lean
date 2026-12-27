module

public import ThinWalks.Axes
public import ThinWalks.CutProof
public import ThinWalks.Removal
public import ThinWalks.Pumping
import ThinWalks.Walk

/-!
# Long gaps

A strip in a gap between two lines with the same list can be taken out. Then the start gets smaller, and
if the lines of the gap have only bounded traffic, the end of the walk can be kept. A start without long
gaps is small.
-/

public section

namespace ThinWalks.Gaps

open CutProof Removal Pumping

/-! ## The occupied values and the gaps of the shorter start -/

/-- Where a value outside of the strip goes. -/
def go (w : Int) (k : Nat) (i : Int) (c : Int) : Int := if c < w then c + 2 * i else c + 2 * (i - k)

variable {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int}

theorem value_removed (z : Square) :
    u.value (plus (along u (part u w k i z)) z) = go w k i (u.value z) := by
  rw [value_along]
  unfold go part
  split <;> omega

theorem go_zero (s : Strip S u w k i) : go w k i 0 = 0 := by
  have := s.wide
  unfold go
  rcases s.ant with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> split <;> omega

/-- On the kept values the map is strictly increasing. -/
theorem go_lt {c d : Int} (hc : c < w ∨ w + 2 * k ≤ c) (hd : d < w ∨ w + 2 * k ≤ d) :
    go w k i c < go w k i d ↔ c < d := by
  unfold go
  split <;> split <;> omega

theorem go_inj {c d : Int} (hc : c < w ∨ w + 2 * k ≤ c) (hd : d < w ∨ w + 2 * k ≤ d)
    (h : go w k i c = go w k i d) : c = d := by
  have a := go_lt (i := i) hc hd
  have b := go_lt (i := i) hd hc
  omega

/-! ## Steps outside of the strip -/

theorem out_cases {e : Edge} (o : out u w k e = true) : u.value e.src < w ∨ w + 2 * k ≤ u.value e.src := by
  unfold out at o
  rwa [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at o

/-! ## Lists without repetitions -/

theorem take_nodup {α : Type} {l : List α} (nd : l.Nodup) (n : Nat) : (l.take n).Nodup :=
  List.Sublist.nodup (List.take_sublist n l) nd

theorem map_nodup {α β : Type} (f : α → β) {l : List α} (nd : l.Nodup)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨new, nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hx => ?_, ih nd fun a ha b hb =>
      inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hx
    have := inj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self e
    exact new (this ▸ hy)

/-! ## A long gap can be made shorter -/

theorem times_across {a : World} {u : Axis} {l : Int} {n : Nat} (h : Across a u l n) :
    times a u l n < times a u l (n + 1) := by
  rw [times_eq, times_eq, path_succ, List.filter_append, List.length_append]
  have := (across_iff a u l n).mp h
  simp [this]

/-- A line that is never crossed more than `B` times is not crossed any more from some time on. -/
theorem quiet_line {a : World} {u : Axis} {l : Int} {B : Nat} (h : ∀ t, times a u l t ≤ B) :
    ∃ t, ∀ n, t ≤ n → ¬Across a u l n := by
  obtain ⟨t, ht⟩ := last_time _ B h
  refine ⟨t, fun n hn c => ?_⟩
  have := times_across c
  have := times_mono a u l hn
  have := ht (n + 1)
  omega

theorem strip_in_gap {S : List Square} {u : Axis} {p q w : Int} {k : Nat} (g : Gap S u p q) (pos : 0 < k)
    (a : LineIn p q w) (b : LineIn p q (w + 2 * k)) : ∃ i, Strip S u w k i := by
  have away : ∀ c, Occupied S u c → c < w ∨ w + 2 * k ≤ c := by
    intro c hc
    have := g.free c
    unfold LineIn at a b
    by_cases h : p < c
    · by_cases h' : c < q
      · exact absurd hc (g.free c h h')
      · right; omega
    · left; omega
  by_cases h : 0 < w
  · exact ⟨0, pos, away, Or.inl ⟨h, rfl⟩⟩
  · refine ⟨k, pos, away, Or.inr ⟨?_, rfl⟩⟩
    rcases away 0 (Or.inl rfl) with h' | h'
    · exact absurd h' h
    · exact h'

/-- If the traffic of one gap is bounded at all times and the gap has
more than `E + 2 C` lines, then there is a strip in it whose removal changes nothing at the end. -/
theorem shorter_calm (S : List Square) (u : Axis) (p q : Int) (B E W : Nat) (g : Gap S u p q)
    (heavy : ∀ t, AtMost E fun l => LineIn p q l ∧ B < times (start S) u l t)
    (light : ∀ t, AtMost W fun m => ∃ l n, LineIn p q l ∧ times (start S) u l t ≤ B ∧
      n < t ∧ Across (start S) u l n ∧ markOn (start S) u n = m)
    (long : ((E + 2 * words B W : Nat) : Int) + 2 < q - p) :
    ∃ w k i, Strip S u w k i ∧ LineIn p q w ∧ LineIn p q (w + 2 * k) ∧
      (Highway (start S) ↔ Highway (start (removed S u w k i))) := by
  obtain ⟨H, lenH, allH⟩ := atMost_list (atMost_ever E
    (fun l t => LineIn p q l ∧ B < times (start S) u l t)
    (fun l s t h hs => ⟨hs.1, Nat.lt_of_lt_of_le hs.2 (times_mono _ _ _ h)⟩) heavy)
  obtain ⟨M, lenM, allM⟩ := atMost_list (atMost_ever W
    (fun m t => ∃ l n, LineIn p q l ∧ (∀ t, times (start S) u l t ≤ B) ∧ n < t ∧ Across (start S) u l n ∧
      markOn (start S) u n = m)
    (fun m s t h => by
      rintro ⟨l, n, a, b, c, d⟩
      exact ⟨l, n, a, b, Nat.lt_of_lt_of_le c h, d⟩)
    fun t L nd h => light t L nd fun m hm => by
      obtain ⟨l, n, a, b, c, d⟩ := h m hm
      exact ⟨l, n, a, b t, c, d⟩)
  -- from some time on no light line is crossed
  have few : ∀ l, LineIn p q l → l ∉ H → ∀ t, times (start S) u l t ≤ B := fun l hl hn t =>
    Nat.le_of_not_lt fun h => hn (allH l ⟨t, hl, h⟩)
  obtain ⟨t, quiet⟩ := common_time
    (fun l t => LineIn p q l → l ∉ H → ∀ n, t ≤ n → ¬Across (start S) u l n)
    (fun l s t h hs a b n hn => hs a b n (Nat.le_trans h hn)) (lines p (q - p - 2).toNat) (by
      intro l _
      by_cases h : LineIn p q l ∧ l ∉ H
      · obtain ⟨t, ht⟩ := quiet_line (few l h.1 h.2)
        exact ⟨t, fun _ _ => ht⟩
      · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩)
  have quiet : ∀ l, LineIn p q l → l ∉ H → ∀ n, t ≤ n → ¬Across (start S) u l n := by
    intro l hl
    refine quiet l ?_ hl
    unfold LineIn at hl
    unfold lines
    rw [List.mem_map]
    refine ⟨(l - p - 2).toNat, ?_, ?_⟩
    · rw [List.mem_range]; omega
    · show p + 2 + ((l - p - 2).toNat : Int) = l
      omega
  obtain ⟨w, k, pos, a, b, a', b', _, same⟩ := two_lines (fun l => list (start S) u l t) M B W lenM p q H []
    (fun x hx => absurd hx List.not_mem_nil)
    (fun l hl hn => ⟨by rw [list_length]; exact few l hl hn t, fun m hm => by
      obtain ⟨n, h1, h2, h3⟩ := mem_list.mp hm
      exact allM m ⟨t, l, n, hl, few l hl hn, h1, h2, h3⟩⟩)
    (by
      rw [List.length_nil, Nat.zero_add, Nat.mul_one]
      omega)
  obtain ⟨i, s⟩ := strip_in_gap g pos a b
  exact ⟨w, k, i, s, a, b, same_end s t same (quiet w a a') (quiet _ b b')⟩

/-! ## The start gets smaller -/

/-- The sum of the distances of all squares, measured on both axes. -/
def weight (S : List Square) : Nat := (S.map fun z => (z.1 + z.2).natAbs + (z.1 - z.2).natAbs).sum

theorem weight_axis (u : Axis) (z : Square) :
    (z.1 + z.2).natAbs + (z.1 - z.2).natAbs = (u.value z).natAbs + (u.other.value z).natAbs := by
  cases u <;> simp only [Axis.value, Axis.other] <;> omega

theorem go_small {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int} (s : Strip S u w k i) {c : Int}
    (hc : Occupied S u c) : (go w k i c).natAbs ≤ c.natAbs := by
  have := s.free c hc
  unfold go
  rcases s.ant with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> split <;> omega

theorem sum_lt (f g : Square → Nat) : ∀ S : List Square, (∀ z ∈ S, f z ≤ g z) → (∃ z ∈ S, f z < g z) →
    (S.map f).sum < (S.map g).sum := by
  intro S
  induction S with
  | nil => rintro _ ⟨z, hz, _⟩; exact absurd hz List.not_mem_nil
  | cons y S ih =>
    intro le lt
    have hy := le y List.mem_cons_self
    have le' : ∀ z ∈ S, f z ≤ g z := fun z hz => le z (List.mem_cons_of_mem _ hz)
    have weak : (S.map f).sum ≤ (S.map g).sum := by
      clear ih lt le hy
      induction S with
      | nil => exact Nat.le_refl _
      | cons x S ih =>
        have := le' x List.mem_cons_self
        have := ih fun z hz => le' z (List.mem_cons_of_mem _ hz)
        simp only [List.map_cons, List.sum_cons]
        omega
    simp only [List.map_cons, List.sum_cons]
    obtain ⟨z, hz, lt⟩ := lt
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · have := ih le' ⟨z, hz, lt⟩
      omega

theorem weight_lt {S : List Square} {u : Axis} {p q w : Int} {k : Nat} {i : Int} (g : Gap S u p q)
    (s : Strip S u w k i) (a : LineIn p q w) (b : LineIn p q (w + 2 * k)) :
    weight (removed S u w k i) < weight S := by
  unfold weight removed
  rw [List.map_map]
  apply sum_lt
  · intro z hz
    have := go_small s (Or.inr ⟨z, hz, rfl⟩)
    show ((_ : Int).natAbs + (_ : Int).natAbs : Nat) ≤ _
    rw [weight_axis u, weight_axis u, value_removed, other_along]
    omega
  · have wide := s.wide
    unfold LineIn at a b
    -- a square on the side that moves
    have side : ∃ z ∈ S, (go w k i (u.value z)).natAbs < (u.value z).natAbs := by
      unfold go
      rcases s.ant with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · rcases g.high with h' | ⟨z, hz, e⟩
        · omega
        · exact ⟨z, hz, by split <;> omega⟩
      · rcases g.low with h' | ⟨z, hz, e⟩
        · omega
        · exact ⟨z, hz, by split <;> omega⟩
    obtain ⟨z, hz, lt⟩ := side
    refine ⟨z, hz, ?_⟩
    show ((_ : Int).natAbs + (_ : Int).natAbs : Nat) < _
    rw [weight_axis u, weight_axis u, value_removed, other_along]
    omega

/-! ## Short gaps give a small extent -/

theorem greatest : ∀ l : List Int, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, x ≤ m := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons y l ih =>
    intro _
    by_cases e : l = []
    · subst e
      exact ⟨y, List.mem_cons_self, fun x hx => by rw [List.mem_singleton.mp hx]; exact Int.le_refl _⟩
    · obtain ⟨m, hm, all⟩ := ih e
      by_cases h : m ≤ y
      · refine ⟨y, List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Int.le_refl _
        · exact Int.le_trans (all x hx) h
      · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · exact all x hx

theorem least (l : List Int) (h : l ≠ []) : ∃ m ∈ l, ∀ x ∈ l, m ≤ x := by
  obtain ⟨m, hm, all⟩ := greatest (l.map fun x => -x) (by simpa using h)
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
  refine ⟨y, hy, fun x hx => ?_⟩
  have := all (-x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  omega

/-- All occupied values of an axis. -/
def values (S : List Square) (u : Axis) : List Int := 0 :: S.map u.value

theorem mem_values {S : List Square} {u : Axis} {c : Int} : c ∈ values S u ↔ Occupied S u c := by
  unfold values Occupied
  rw [List.mem_cons, List.mem_map]

theorem spread {S : List Square} {u : Axis} {G : Nat} (short : ∀ p q, Gap S u p q → q - p ≤ G) :
    ∀ n x y, Occupied S u x → Occupied S u y → x ≤ y →
      ((values S u).filter fun c => decide (x < c ∧ c ≤ y)).length ≤ n → y - x ≤ (n * G : Nat) := by
  intro n
  induction n with
  | zero =>
    intro x y hx hy le few
    by_cases e : x = y
    · rw [e]; omega
    · have : 0 < ((values S u).filter fun c => decide (x < c ∧ c ≤ y)).length :=
        List.length_pos_of_mem (a := y) (List.mem_filter.mpr ⟨mem_values.mpr hy, by simp; omega⟩)
      omega
  | succ n ih =>
    intro x y hx hy le few
    by_cases e : x = y
    · rw [e]; omega
    · -- the neighbour below `y`
      have some : (values S u).filter (fun c => decide (c < y)) ≠ [] :=
        List.ne_nil_of_mem (List.mem_filter.mpr ⟨mem_values.mpr hx, by simp; omega⟩)
      obtain ⟨p, hp, all⟩ := greatest _ some
      obtain ⟨hp, lt⟩ := List.mem_filter.mp hp
      have lt : p < y := of_decide_eq_true lt
      have above := all x (List.mem_filter.mpr ⟨mem_values.mpr hx, by simp; omega⟩)
      have g : Gap S u p y := ⟨mem_values.mp hp, hy, lt, fun c h h' occ => by
        have := all c (List.mem_filter.mpr ⟨mem_values.mpr occ, by simp; omega⟩)
        omega⟩
      have less : ((values S u).filter fun c => decide (x < c ∧ c ≤ p)).length <
          ((values S u).filter fun c => decide (x < c ∧ c ≤ y)).length := by
        have parts := count_parts (fun c => decide (x < c ∧ c ≤ p)) (fun c => decide (p < c ∧ c ≤ y))
          (fun c => decide (x < c ∧ c ≤ y)) (values S u) (by
            intro c _
            constructor
            · rw [Bool.eq_iff_iff]; simp; omega
            · rw [Bool.eq_false_iff]; simp; omega)
        have : 0 < ((values S u).filter fun c => decide (p < c ∧ c ≤ y)).length :=
          List.length_pos_of_mem (a := y) (List.mem_filter.mpr ⟨mem_values.mpr hy, by simp; omega⟩)
        omega
      have a := ih x p hx (mem_values.mp hp) above (by omega)
      have b := short p y g
      rw [Nat.succ_mul]
      omega

theorem spread_all {S : List Square} {u : Axis} {G K : Nat} (short : ∀ p q, Gap S u p q → q - p ≤ G)
    (few : S.length ≤ K) {x y : Int} (hx : Occupied S u x) (hy : Occupied S u y) : y - x ≤ (K * G : Nat) := by
  by_cases le : x ≤ y
  · refine spread short K x y hx hy le ?_
    have parts := split_length (fun c => decide (x < c ∧ c ≤ y)) (values S u)
    have : 0 < ((values S u).filter fun c => !decide (x < c ∧ c ≤ y)).length :=
      List.length_pos_of_mem (a := x) (List.mem_filter.mpr ⟨mem_values.mpr hx, by simp⟩)
    have : (values S u).length = S.length + 1 := by simp [values]
    omega
  · omega

end ThinWalks.Gaps
