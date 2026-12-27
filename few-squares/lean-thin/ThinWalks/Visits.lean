module

public import ThinWalks.Defs
public import ThinWalks.Removal
public import ThinWalks.Pumping
import ThinWalks.Walk

/-!
# A thin walk visits every square only a few times

First a local inequality: a square is left at most twice as often as its two upper neighbours together,
up to a constant. So a square below an empty level is left only a few times. In a thin walk there is
such a level near every square.
-/

public section

namespace ThinWalks.Visits

open CutProof Removal Pumping Walk

/-! ## Counting the visits -/

/-- How often the ant leaves the square `z` in the first `t` steps. -/
@[expose] def visits (a : World) (z : Square) (t : Nat) : Nat :=
  ((List.range t).filter fun n => decide ((run n a).pos = z)).length

theorem visits_succ (a : World) (z : Square) (t : Nat) :
    visits a z (t + 1) = visits a z t + if (run t a).pos = z then 1 else 0 := by
  unfold visits
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : (run t a).pos = z <;> simp [h]

theorem visits_none {a : World} {z : Square} {t : Nat} (h : ¬Left a t z) : visits a z t = 0 := by
  unfold visits
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro n hn yes
  exact h ⟨n, List.mem_range.mp hn, of_decide_eq_true yes⟩

/-! ## The four directions -/

/-- The height of a square, if the directions `h` and `h + 1` lead up. -/
@[expose] def up : Fin 4 → Square → Int
  | 0, z => z.1 + z.2
  | 1, z => z.1 - z.2
  | 2, z => -(z.1 + z.2)
  | 3, z => -(z.1 - z.2)

theorem up_first (h : Fin 4) (z : Square) : up h (plus z (unit h)) = up h z + 1 := by
  match h with
  | 0 | 1 | 2 | 3 => simp only [up, plus, unit]; omega

theorem up_second (h : Fin 4) (z : Square) : up h (plus z (unit (h + 1))) = up h z + 1 := by
  match h with
  | 0 | 1 | 2 | 3 => simp only [up, plus, unit, Fin.isValue, Fin.reduceAdd]; omega

theorem side_first (h : Fin 4) (z : Square) : up (h + 1) (plus z (unit h)) = up (h + 1) z - 1 := by
  match h with
  | 0 | 1 | 2 | 3 => simp only [up, plus, unit, Fin.isValue, Fin.reduceAdd]; omega

theorem side_second (h : Fin 4) (z : Square) : up (h + 1) (plus z (unit (h + 1))) = up (h + 1) z + 1 := by
  match h with
  | 0 | 1 | 2 | 3 => simp only [up, plus, unit, Fin.isValue, Fin.reduceAdd]; omega

/-- The heading of the ant and its square have the same parity. -/
theorem parity (S : List Square) (t : Nat) :
    ((run t (start S)).pos.1 + (run t (start S)).pos.2 + ((run t (start S)).dir.val : Int)) % 2 = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pos_succ, dir_succ]
    generalize (run t (start S)).pos = p at *
    generalize (run t (start S)).dir = d at *
    generalize reads (start S) t = b
    match d, b with
    | 0, true | 1, true | 2, true | 3, true | 0, false | 1, false | 2, false | 3, false =>
      simp only [turn, plus, unit, Fin.isValue, Fin.reduceAdd, ↓reduceIte, Bool.false_eq_true] at ih ⊢
      simp at ih ⊢
      omega

/-! ## The local inequality -/

/-- The colour for which a visit of `z` always uses one of the two upper neighbours. -/
def gain (h : Fin 4) (z : Square) : Bool := decide ((z.1 + z.2 + (h.val : Int)) % 2 ≠ 0)

/-- The visits of `z` in which the ant reads this colour. -/
def gains (a : World) (h : Fin 4) (z : Square) (t : Nat) : Nat :=
  ((List.range t).filter fun n => decide ((run n a).pos = z ∧ reads a n = gain h z)).length

theorem gains_succ (a : World) (h : Fin 4) (z : Square) (t : Nat) :
    gains a h z (t + 1) = gains a h z t + if (run t a).pos = z ∧ reads a t = gain h z then 1 else 0 := by
  unfold gains
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases c : (run t a).pos = z ∧ reads a t = gain h z <;> simp [c]

/-- Every second visit finds this colour. -/
theorem half (a : World) (h : Fin 4) (z : Square) (t : Nat) :
    visits a z t ≤ 2 * gains a h z t + if (run t a).black z = gain h z then 1 else 0 := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [visits_succ, gains_succ, black_succ]
    by_cases p : (run t a).pos = z
    · subst p
      have e : reads a t = (run t a).black (run t a).pos := rfl
      rw [e]
      cases h1 : (run t a).black (run t a).pos <;> cases h2 : gain h (run t a).pos <;>
        simp only [h1, h2] at ih ⊢ <;> simp at ih ⊢ <;> omega
    · have p' : z ≠ (run t a).pos := fun e => p e.symm
      simp only [p, p', false_and, ↓reduceIte] at ih ⊢
      omega

theorem unit_plus_inj (z : Square) (d e : Fin 4) (h : plus z (unit d) = plus z (unit e)) : d = e := by
  have key : ∀ d e : Fin 4, unit d = unit e → d = e := by decide
  apply key
  simp only [plus, Prod.mk.injEq] at h
  apply Prod.ext <;> omega

theorem plus_unit_ne (z : Square) (d : Fin 4) : plus z (unit d) ≠ z := by
  intro h
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  match d with
  | 0 | 1 | 2 | 3 => simp only [plus, unit] at a b; omega

/-- Two steps from `z` lead back to `z` only if the second one turns back. -/
theorem back_again (z : Square) (d e : Fin 4) (h : plus (plus z (unit d)) (unit e) = z) : e = d + 2 := by
  have key : ∀ d e : Fin 4, (unit d).1 + (unit e).1 = 0 → (unit d).2 + (unit e).2 = 0 → e = d + 2 := by decide
  have a := congrArg Prod.fst h
  have b := congrArg Prod.snd h
  simp only [plus] at a b
  exact key d e (by omega) (by omega)

/-- What a visit with the gaining colour does. -/
theorem visit_gains (z : Square) (h d : Fin 4) (par : (z.1 + z.2 + (d.val : Int)) % 2 = 0)
    (low : d = h ∨ d = h + 1) : turn (gain h z) d = h ∨ turn (gain h z) d = h + 1 := by
  unfold gain turn
  generalize z.1 + z.2 = c at *
  rcases low with rfl | rfl
  · have : decide ((c + (d.val : Int)) % 2 ≠ 0) = false := decide_eq_false (by omega)
    rw [this]
    exact Or.inr rfl
  · have odd : ∀ h : Fin 4, ((h + 1 : Fin 4).val : Int) % 2 ≠ (h.val : Int) % 2 := by decide
    have := odd h
    have : decide ((c + (h.val : Int)) % 2 ≠ 0) = true := decide_eq_true (by omega)
    rw [this]
    left
    have : ∀ h : Fin 4, h + 1 + 3 = h := by decide
    exact this h

/-- The visits with the gaining colour, against the visits of the two upper neighbours. -/
theorem gains_le (S : List Square) (h : Fin 4) (z : Square) (t : Nat) :
    let e := visits (start S) (plus z (unit h)) t + visits (start S) (plus z (unit (h + 1))) t
    let g := gains (start S) h z t
    let p := (run t (start S)).pos
    let d := (run t (start S)).dir
    g ≤ e + 2 ∧ (p = z → g ≤ e + 1) ∧ (p = z → d ≠ h → d ≠ h + 1 → g ≤ e) ∧
      (¬(p = plus z (unit h) ∧ d = h) → ¬(p = plus z (unit (h + 1)) ∧ d = h + 1) → g ≤ e + 1) := by
  induction t with
  | zero => exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _, fun _ _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | succ t ih =>
    have par := parity S t
    simp only [visits_succ, gains_succ, pos_succ, dir_succ] at ih ⊢
    generalize visits (start S) (plus z (unit h)) t = e1 at *
    generalize visits (start S) (plus z (unit (h + 1))) t = e2 at *
    generalize gains (start S) h z t = g at *
    generalize (run t (start S)).pos = p at *
    generalize (run t (start S)).dir = d at *
    generalize reads (start S) t = b at *
    obtain ⟨i1, i2, i3, i4⟩ := ih
    have n1 := plus_unit_ne z h
    have n2 := plus_unit_ne z (h + 1)
    have n12 : plus z (unit h) ≠ plus z (unit (h + 1)) := fun e => by
      have := unit_plus_inj z _ _ e
      have key : ∀ h : Fin 4, h ≠ h + 1 := by decide
      exact key h this
    by_cases pz : p = z
    · subst pz
      have i2 := i2 rfl
      have i3 := i3 rfl
      have away : plus p (unit (turn b d)) ≠ p := plus_unit_ne p _
      simp only [n1.symm, n2.symm, ↓reduceIte, true_and, away, false_implies]
      by_cases c : b = gain h p
      · rw [case_yes c]
        by_cases low : d = h ∨ d = h + 1
        · have next := visit_gains p h d par low
          rw [← c] at next
          refine ⟨by omega, fun a b => ?_⟩
          rcases next with x | x
          · exact absurd ⟨by rw [x], x⟩ a
          · exact absurd ⟨by rw [x], x⟩ b
        · have := i3 (fun x => low (Or.inl x)) (fun x => low (Or.inr x))
          exact ⟨by omega, fun _ _ => by omega⟩
      · rw [case_no c]
        exact ⟨by omega, fun _ _ => by omega⟩
    · simp only [pz, false_and, ↓reduceIte]
      by_cases p1 : p = plus z (unit h)
      · have p2 : ¬p = plus z (unit (h + 1)) := fun e => n12 (p1.symm.trans e)
        rw [case_yes p1, case_no p2]
        refine ⟨by omega, fun back => ?_, fun back _ _ => ?_, fun _ _ => by omega⟩
        all_goals
          rw [p1] at back
          have e := back_again z h _ back
          have : d ≠ h := by
            intro x
            subst x
            have key : ∀ (b : Bool) (d : Fin 4), turn b d ≠ d + 2 := by decide
            exact key b d e
          have := i4 (fun x => this x.2) (fun x => p2 x.1)
          omega
      · by_cases p2 : p = plus z (unit (h + 1))
        · rw [case_no p1, case_yes p2]
          refine ⟨by omega, fun back => ?_, fun back _ _ => ?_, fun _ _ => by omega⟩
          all_goals
            rw [p2] at back
            have e := back_again z (h + 1) _ back
            have : d ≠ h + 1 := by
              intro x
              subst x
              have key : ∀ (b : Bool) (d : Fin 4), turn b d ≠ d + 2 := by decide
              exact key b _ e
            have := i4 (fun x => p1 x.1) (fun x => this x.2)
            omega
        · rw [case_no p1, case_no p2]
          have := i4 (fun x => p1 x.1) (fun x => p2 x.1)
          refine ⟨by omega, fun _ => by omega, fun back n1 n2 => ?_, fun _ _ => by omega⟩
          -- the ant comes from a lower neighbour
          exfalso
          have key : ∀ e : Fin 4, e = h ∨ e = h + 1 ∨ e = h + 2 ∨ e = h + 3 := by
            have : ∀ h e : Fin 4, e = h ∨ e = h + 1 ∨ e = h + 2 ∨ e = h + 3 := by decide
            exact this h
          have undo : ∀ e : Fin 4, plus p (unit (e + 2)) = z → p = plus z (unit e) := by
            intro e x
            have op : ∀ e : Fin 4, (unit (e + 2)).1 = -(unit e).1 ∧ (unit (e + 2)).2 = -(unit e).2 := by decide
            rw [← x]
            simp only [plus, op e]
            apply Prod.ext <;> simp only <;> omega
          rcases key (turn b d) with x | x | x | x
          · exact n1 x
          · exact n2 x
          · exact p1 (undo h (by rw [← x]; exact back))
          · refine p2 (undo (h + 1) ?_)
            have : ∀ h : Fin 4, h + 1 + 2 = h + 3 := by decide
            rw [this, ← x]
            exact back

/-- **The local inequality.** -/
theorem local_visits (S : List Square) (h : Fin 4) (z : Square) (t : Nat) :
    visits (start S) z t ≤
      2 * (visits (start S) (plus z (unit h)) t + visits (start S) (plus z (unit (h + 1))) t) + 5 := by
  have a := half (start S) h z t
  have b := (gains_le S h z t).1
  split at a <;> omega

/-- A bound on a higher level gives a bound for the square below it. -/
theorem cone (S : List Square) (t : Nat) (h : Fin 4) (b : Nat) : ∀ (m : Nat) (z : Square),
    (∀ y, up h y = up h z + m → up (h + 1) z - m ≤ up (h + 1) y → up (h + 1) y ≤ up (h + 1) z + m →
      visits (start S) y t + 2 ≤ b) → visits (start S) z t + 2 ≤ 4 ^ m * b := by
  intro m
  induction m with
  | zero => intro z all; rw [Nat.pow_zero, Nat.one_mul]; exact all z (by simp) (by simp) (by simp)
  | succ m ih =>
    intro z all
    have a := ih (plus z (unit h)) fun y h1 h2 h3 => by
      rw [up_first] at h1
      rw [side_first] at h2 h3
      exact all y (by omega) (by omega) (by omega)
    have c := ih (plus z (unit (h + 1))) fun y h1 h2 h3 => by
      rw [up_second] at h1
      rw [side_second] at h2 h3
      exact all y (by omega) (by omega) (by omega)
    have := local_visits S h z t
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
    omega

/-! ## Few lines carry all squares -/

theorem apart_on {L : List Square} (h : Apart L) (u : Axis) : (L.map u.value).Nodup := by
  cases u
  · exact h.1
  · exact h.2

theorem apart_of {L : List Square} (h : ∀ u : Axis, (L.map u.value).Nodup) : Apart L := ⟨h .sum, h .diff⟩

/-- The squares that a thin walk leaves lie on at most `r` lines of the one axis and `r` of the other. -/
theorem cover {r : Nat} {a : World} {t : Nat} (thin : ThinTo r a t) (u : Axis) :
    ∃ X Y : List Int, X.length ≤ r ∧ Y.length ≤ r ∧ ∀ z, Left a t z → u.value z ∈ X ∨ u.other.value z ∈ Y := by
  apply Classical.byContradiction
  intro no
  have more : ∀ n, ∃ L : List Square, L.length = n ∧ Apart L ∧ ∀ z ∈ L, Left a t z := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl, apart_of fun _ => List.nodup_nil, fun z hz => absurd hz List.not_mem_nil⟩
    | succ n ih =>
      obtain ⟨L, len, apart, left⟩ := ih
      have le := thin L apart left
      apply Classical.byContradiction
      intro none
      refine no ⟨L.map u.value, L.map u.other.value, by simpa using le, by simpa using le, fun z hz => ?_⟩
      apply Classical.byContradiction
      intro new
      rw [not_or] at new
      refine none ⟨z :: L, by simp [len], apart_of fun v => ?_, fun y hy => ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        have : v = u ∨ v = u.other := by cases u <;> cases v <;> simp [Axis.other]
        rcases this with rfl | rfl
        · exact ⟨new.1, apart_on apart _⟩
        · exact ⟨new.2, apart_on apart _⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hz
        · exact left y hy
  obtain ⟨L, len, apart, left⟩ := more (r + 1)
  have := thin L apart left
  omega

/-- The value `c` has a distance greater than `r` from all values in `X`. -/
@[expose] def Safe (r : Nat) (X : List Int) (c : Int) : Prop := ∀ x ∈ X, c + r < x ∨ x + r < c

/-- `n` neighbouring values are not all in a list with fewer entries. -/
theorem one_free (Y : List Int) (c : Int) (n : Nat) (h : Y.length < n) : ∃ j : Nat, j < n ∧ c + j ∉ Y := by
  apply Classical.byContradiction
  intro no
  have nd : ((List.range n).map fun j : Nat => c + j).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp fun h e => h (by omega)
  have := nodup_le nd (m := Y) fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact Classical.byContradiction fun h' => no ⟨j, List.mem_range.mp hj, h'⟩
  rw [List.length_map, List.length_range] at this
  omega

/-- The direction in which the values of an axis grow. -/
def way : Axis → Fin 4
  | .sum => 0
  | .diff => 1

theorem way_up (u : Axis) (z : Square) : up (way u) z = u.value z := by cases u <;> rfl

theorem way_side (u : Axis) (z : Square) :
    up (way u + 1) z = u.other.value z ∨ up (way u + 1) z = -u.other.value z := by
  cases u
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `few r ≥ 2`. -/
theorem few_pos (r : Nat) : 2 ≤ few r := by
  have : 0 < 4 ^ r := Nat.pow_pos (by omega)
  unfold few
  omega

variable {S : List Square} {r t : Nat} {u : Axis} {X Y : List Int}

/-- A square with a safe value is left only a few times. -/
theorem visits_safe (lenY : Y.length ≤ r)
    (all : ∀ z, Left (start S) t z → u.value z ∈ X ∨ u.other.value z ∈ Y) (z : Square)
    (safe : Safe r X (u.value z)) : visits (start S) z t + 2 ≤ few r := by
  obtain ⟨j, hj, free⟩ := one_free Y (u.other.value z) (r + 1) (by omega)
  have := cone S t (way u.other) 2 j z fun y h1 h2 h3 => by
    rw [way_up, way_up] at h1
    have oo : u.other.other = u := by cases u <;> rfl
    have near : u.value z - j ≤ u.value y ∧ u.value y ≤ u.value z + j := by
      have a := way_side u.other y
      have b := way_side u.other z
      rw [oo] at a b
      have c : (up (way u.other + 1) y = u.value y ∧ up (way u.other + 1) z = u.value z) ∨
          (up (way u.other + 1) y = -u.value y ∧ up (way u.other + 1) z = -u.value z) := by
        cases u
        · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
      omega
    have none : ¬Left (start S) t y := by
      intro l
      rcases all y l with h | h
      · have := safe _ h; omega
      · rw [h1] at h; exact free h
    rw [visits_none none]
    exact Nat.le_refl _
  refine Nat.le_trans this ?_
  unfold few
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **In a thin walk no square is left often.** -/
theorem visits_le (lenX : X.length ≤ r) (lenY : Y.length ≤ r)
    (all : ∀ z, Left (start S) t z → u.value z ∈ X ∨ u.other.value z ∈ Y) (z : Square) :
    visits (start S) z t + 2 ≤ most r := by
  let near : List Int := X.flatMap fun x => (List.range (2 * r + 1)).map fun j : Nat => x - r + j
  have len : near.length ≤ r * (2 * r + 1) := by
    have := flat_length (fun x : Int => (List.range (2 * r + 1)).map fun j : Nat => x - r + j) (2 * r + 1) X
      (fun x _ => by simp)
    exact Nat.le_trans this (Nat.mul_le_mul_right _ lenX)
  obtain ⟨j, hj, free⟩ := one_free near (u.value z) (r * (2 * r + 1) + 1) (by omega)
  have safe : Safe r X (u.value z + j) := by
    intro x hx
    apply Classical.byContradiction
    intro no
    refine free (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨(u.value z + j - x + r).toNat, ?_, ?_⟩⟩)
    · rw [List.mem_range]; omega
    · omega
  have := cone S t (way u) (few r) j z fun y h1 _ _ => by
    rw [way_up, way_up] at h1
    exact visits_safe lenY all y (by rw [h1]; exact safe)
  refine Nat.le_trans this ?_
  unfold most
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Local time, in words without the lists `X` and `Y`.** -/
theorem visits_most (thin : ThinTo r (start S) t) (z : Square) : visits (start S) z t < most r := by
  obtain ⟨X, Y, lenX, lenY, all⟩ := cover thin .sum
  have := visits_le lenX lenY all z
  omega

end ThinWalks.Visits
