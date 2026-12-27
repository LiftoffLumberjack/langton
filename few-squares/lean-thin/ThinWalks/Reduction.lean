module

public import ThinWalks.Defs
public import ThinWalks.Lines
public import ThinWalks.Gaps
import ThinWalks.Walk

/-!
# The finite reduction for thin walks

If a gap is long and the walk is thin, then a strip can be taken out so that the start stays bad: not
thin, or without the highway. So the starts of an explicit extent decide the question for all starts.
-/

public section

namespace ThinWalks.Reduction

open CutProof Removal Pumping Walk Gaps Visits Lines

/-! ## Too many squares survive -/

/-- A step whose line lies outside of the strip begins outside of the strip. -/
theorem line_out {u : Axis} {w : Int} {k : Nat} {e : Edge} (f : lineOf u e < w ∨ w + 2 * k < lineOf u e) :
    out u w k e = true := by
  unfold out
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  unfold lineOf at f
  split at f <;> omega

/-- Too many squares are witnessed by `r + 1` steps. If the strip touches none of them, then the start
without the strip is not thin, too. -/
theorem too_wide {S : List Square} {r t : Nat} (bad : ¬ThinTo r (start S) t) : ∃ Y : List Edge,
    Y.length = r + 1 ∧ ∀ u w k i, Strip S u w k i → list (start S) u w t = list (start S) u (w + 2 * k) t →
      (∀ e ∈ Y, lineOf u e < w ∨ w + 2 * k < lineOf u e) → ∃ t', ¬ThinTo r (start (removed S u w k i)) t' := by
  unfold ThinTo at bad
  simp only [Classical.not_forall] at bad
  obtain ⟨L, apart, left, big⟩ := bad
  have choice : ∀ z, ∃ n, z ∈ L → n < t ∧ (run n (start S)).pos = z := by
    intro z
    by_cases h : z ∈ L
    · obtain ⟨n, a, b⟩ := left z h
      exact ⟨n, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice choice
  have hf : ∀ z ∈ L.take (r + 1), f z < t ∧ (run (f z) (start S)).pos = z := fun z hz =>
    hf z (List.mem_of_mem_take hz)
  have len : (L.take (r + 1)).length = r + 1 := by rw [List.length_take]; omega
  refine ⟨(L.take (r + 1)).map fun z => nextEdge (run (f z) (start S)), by rw [List.length_map, len], ?_⟩
  intro u w k i s same free
  obtain ⟨t', count⟩ := steps s t same
  have o : ∀ z ∈ L.take (r + 1), out u w k (nextEdge (run (f z) (start S))) = true := fun z hz =>
    line_out (free _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
  have kept : ∀ z ∈ L.take (r + 1), u.value z < w ∨ w + 2 * k ≤ u.value z := fun z hz => by
    have := out_cases (o z hz)
    have e : (nextEdge (run (f z) (start S))).src = z := (hf z hz).2
    rwa [e] at this
  refine ⟨t', fun thin => ?_⟩
  have most := thin ((L.take (r + 1)).map fun z => plus (along u (part u w k i z)) z) (apart_of ?_) ?_
  · rw [List.length_map, len] at most
    omega
  · intro v
    have nd : ((L.take (r + 1)).map v.value).Nodup := (apart_on apart v).sublist ((List.take_sublist _ _).map _)
    rw [List.map_map]
    have : v = u ∨ v = u.other := by cases u <;> cases v <;> simp [Axis.other]
    rcases this with rfl | rfl
    · have e : (L.take (r + 1)).map (v.value ∘ fun z => plus (along v (part v w k i z)) z) =
          ((L.take (r + 1)).map v.value).map (go w k i) := by
        rw [List.map_map]
        exact List.map_congr_left fun z _ => value_removed z
      rw [e]
      refine map_nodup _ nd fun c hc d hd h => ?_
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hc
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hd
      exact go_inj (kept y hy) (kept z hz) h
    · have e : (L.take (r + 1)).map (u.other.value ∘ fun z => plus (along u (part u w k i z)) z) =
          (L.take (r + 1)).map u.other.value := List.map_congr_left fun z _ => other_along _ _ _
      rw [e]
      exact nd
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨early, pos⟩ := hf z hz
    have src : (nextEdge (run (f z) (start S))).src = z := pos
    have c := count fun e => decide (e.src = plus (along u (part u w k i z)) z)
    have : 0 < ((path t (start S)).filter fun e => out u w k e &&
        decide ((image u w k i e).src = plus (along u (part u w k i z)) z)).length := by
      refine List.length_pos_of_mem (List.mem_filter.mpr ⟨mem_path.mpr ⟨f z, early, rfl⟩, ?_⟩)
      rw [o z hz, Bool.true_and, decide_eq_true_eq]
      show plus (along u (part u w k i (nextEdge _).src)) (nextEdge _).src = _
      rw [src]
    rw [← c] at this
    obtain ⟨e, he⟩ := List.exists_mem_of_length_pos this
    obtain ⟨he, h⟩ := List.mem_filter.mp he
    obtain ⟨n, hn, rfl⟩ := mem_path.mp he
    exact ⟨n, hn, of_decide_eq_true h⟩

/-! ## A long gap can be made shorter -/

/-- If the walk is not thin, then this remains so without some strip of the gap. -/
theorem shorter_wide {S : List Square} {u : Axis} {p q : Int} {r : Nat} (g : Gap S u p q)
    (long : (wide r : Int) + 2 < q - p) (bad : ¬Thin r S) :
    ∃ w k i, Strip S u w k i ∧ LineIn p q w ∧ LineIn p q (w + 2 * k) ∧ ¬Thin r (removed S u w k i) := by
  obtain ⟨t, old, new⟩ := first_failure (fun t => ThinTo r (start S) t) (fun L _ left => by
    cases L with
    | nil => exact Nat.zero_le _
    | cons z L =>
      obtain ⟨n, hn, _⟩ := left z List.mem_cons_self
      exact absurd hn (Nat.not_lt_zero _)) bad
  have old := thin_traffic old
  obtain ⟨Y, lenY, hY⟩ := too_wide new
  obtain ⟨H, lenH, allH⟩ := atMost_list (old.heavy u p q g)
  obtain ⟨M, lenM, allM⟩ := atMost_list (old.light u p q g)
  have number : wide r = odd r + r + 2 + 2 * (r + 2) * words (often r) (kinds r) := rfl
  obtain ⟨w, k, pos, a, b, _, _, apart, same⟩ := two_lines (fun l => list (start S) u l (t + 1)) M (often r)
    (kinds r) lenM p q
    (lineOf u (nextEdge (run t (start S))) :: (Y.map (lineOf u) ++ H)) (Y.map (lineOf u))
    (fun x hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    (fun l hl hn => by
      rw [List.mem_cons, List.mem_append] at hn
      have last : lineOf u (nextEdge (run t (start S))) ≠ l := fun h => hn (Or.inl h.symm)
      have light : times (start S) u l t ≤ often r :=
        Nat.le_of_not_lt fun h => hn (Or.inr (Or.inr (allH l ⟨hl, h⟩)))
      show (list (start S) u l (t + 1)).length ≤ often r ∧ ∀ m ∈ list (start S) u l (t + 1), m ∈ M
      rw [list_succ _ _ _ _ last, list_length]
      refine ⟨light, fun m hm => ?_⟩
      obtain ⟨n, h1, h2, h3⟩ := mem_list.mp hm
      exact allM m ⟨l, n, hl, light, h1, h2, h3⟩)
    (by
      rw [List.length_cons, List.length_append, List.length_map, lenY, show r + 1 + 1 = r + 2 from rfl]
      omega)
  obtain ⟨i, s⟩ := strip_in_gap g pos a b
  obtain ⟨t', ht'⟩ := hY u w k i s same fun e he => apart _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  exact ⟨w, k, i, s, a, b, fun thin => ht' (thin t')⟩

/-- If the start is bad, then this remains so without some strip of the gap. -/
theorem shorter_bad {S : List Square} {u : Axis} {p q : Int} {r : Nat} (g : Gap S u p q)
    (long : (wide r : Int) + 2 < q - p) (bad : ¬(Thin r S ∧ Highway (start S))) :
    ∃ w k i, Strip S u w k i ∧ LineIn p q w ∧ LineIn p q (w + 2 * k) ∧
      ¬(Thin r (removed S u w k i) ∧ Highway (start (removed S u w k i))) := by
  by_cases thin : Thin r S
  · have number : wide r = odd r + r + 2 + 2 * (r + 2) * words (often r) (kinds r) := rfl
    have : 2 * 1 * words (often r) (kinds r) ≤ 2 * (r + 2) * words (often r) (kinds r) :=
      Nat.mul_le_mul_right _ (by omega)
    obtain ⟨w, k, i, s, a, b, same⟩ := shorter_calm S u p q (often r) (odd r) (kinds r) g
      (fun t => (thin_traffic (thin t)).heavy u p q g) (fun t => (thin_traffic (thin t)).light u p q g) (by omega)
    exact ⟨w, k, i, s, a, b, fun good => bad ⟨thin, same.mpr good.2⟩⟩
  · obtain ⟨w, k, i, s, a, b, no⟩ := shorter_wide g long thin
    exact ⟨w, k, i, s, a, b, fun good => no good.1⟩

/-! ## The descent -/

/-- Short gaps give a small extent. -/
theorem extent_short {S : List Square} {K G : Nat} (short : ∀ u p q, Gap S u p q → q - p ≤ (G : Int))
    (few : S.length ≤ K) : Extent S (2 * K * G) := by
  have ends : ∀ u, ∃ a a' : Int, (∀ c, Occupied S u c → a ≤ c ∧ c ≤ a') ∧ a' - a ≤ (K * G : Nat) := by
    intro u
    obtain ⟨a, ha, low⟩ := least (values S u) (List.ne_nil_of_mem (mem_values.mpr (Or.inl rfl)))
    obtain ⟨a', ha', high⟩ := greatest (values S u) (List.ne_nil_of_mem (mem_values.mpr (Or.inl rfl)))
    exact ⟨a, a', fun c hc => ⟨low c (mem_values.mpr hc), high c (mem_values.mpr hc)⟩,
      spread_all (short u) few (mem_values.mp ha) (mem_values.mp ha')⟩
  obtain ⟨a, a', ha, la⟩ := ends .sum
  obtain ⟨b, b', hb, lb⟩ := ends .diff
  refine ⟨a, a', b, b', ha, hb, ?_⟩
  rw [Nat.mul_assoc]
  omega

/-- If a bad start with a long gap always gives a smaller bad one, then the small starts decide. -/
theorem descend (K T : Nat) (G : List Square → Prop)
    (step : ∀ S u p q, Gap S u p q → (T : Int) + 2 < q - p → ¬G S →
      ∃ w k i, Strip S u w k i ∧ LineIn p q w ∧ LineIn p q (w + 2 * k) ∧ ¬G (removed S u w k i))
    (small : ∀ S : List Square, S.length ≤ K → Extent S (2 * K * (T + 2)) → G S) :
    ∀ S : List Square, S.length ≤ K → G S := by
  have all : ∀ n, ∀ S : List Square, weight S < n → S.length ≤ K → G S := by
    intro n
    induction n with
    | zero => intro S h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro S hw hS
      apply Classical.byContradiction
      intro bad
      refine bad (small S hS (extent_short (fun u p q g => Classical.byContradiction fun long => ?_) hS))
      obtain ⟨w, k, i, s, a, b, no⟩ := step S u p q g (by omega) bad
      have := weight_lt g s a b
      exact no (ih _ (by omega) (by unfold removed; rw [List.length_map]; exact hS))
  exact fun S hS => all _ S (Nat.lt_succ_self _) hS

end ThinWalks.Reduction

namespace ThinWalks

/-- **The reduction for thin walks.** If every start with at most `K` black squares and extent at most
`size K r` has an `r`-thin walk that ends on the highway, then so has every start with at most `K` black
squares. -/
theorem thin_reduction (K r : Nat)
    (small : ∀ S : List Square, S.length ≤ K → Extent S (size K r) → Thin r S ∧ Highway (start S)) :
    ∀ S : List Square, S.length ≤ K → Thin r S ∧ Highway (start S) :=
  Reduction.descend K (wide r) (fun S => Thin r S ∧ Highway (start S))
    (fun _ _ _ _ => Reduction.shorter_bad) small

end ThinWalks
