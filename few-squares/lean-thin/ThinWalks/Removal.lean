module

public import ThinWalks.CutProof
public import ThinWalks.Axes
import ThinWalks.Walk
import ThinWalks.Period

/-!
# Taking a strip out: what happens to each single step

The strip lies between two lines `w` and `w + 2k` of any axis, the ant stands on either side of it,
and the two lines have the same list of crossings in the first `t` steps. Then the start without the
strip makes, in some number of steps, exactly the steps of the old walk outside of the strip, each
one moved with its side of the strip. The gluing itself is the theorem `stitch` of the file
`CutProof`; its proof comes from the Codex agent. Here only the numbers of steps count, not their order.
-/

public section

namespace ThinWalks.Removal

open CutProof Walk

/-! ## Counting the steps of a glued walk -/

theorem glue_count {c : Region} {a b z : List Edge} (j : Interleave c a b z) (P : Edge → Bool) :
    (z.filter P).length = (a.filter fun e => c e.src && P e).length +
      (b.filter fun e => !c e.src && P e).length := by
  induction j with
  | done => rfl
  | @lower e a b z _ _ ih => cases h : c e.src <;> cases hp : P e <;> simp [h, hp, ih] <;> omega
  | @upper e a b z _ _ ih => cases h : c e.src <;> cases hp : P e <;> simp [h, hp, ih] <;> omega
  | @both e a b z _ _ ih => cases h : c e.src <;> cases hp : P e <;> simp [h, hp, ih] <;> omega

theorem count_mono {α : Type} (P Q : α → Bool) (l : List α) (h : ∀ x ∈ l, P x = true → Q x = true) :
    (l.filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x List.mem_cons_self
    cases hp : P x <;> cases hq : Q x <;> simp_all <;> omega

theorem count_congr {α : Type} (P Q : α → Bool) (l : List α) (h : ∀ x ∈ l, P x = Q x) :
    (l.filter P).length = (l.filter Q).length := by
  rw [List.filter_congr h]

theorem count_parts {α : Type} (P Q R : α → Bool) (l : List α)
    (h : ∀ x ∈ l, (R x = (P x || Q x)) ∧ (P x && Q x) = false) :
    (l.filter P).length + (l.filter Q).length = (l.filter R).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨a, b⟩ := h x List.mem_cons_self
    cases hp : P x <;> cases hq : Q x <;> simp_all <;> omega

/-! ## The steps of a walk -/

theorem path_eq (a : World) (n : Nat) : path n a = (List.range n).map fun i => nextEdge (run i a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [path, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl

theorem mem_path {a : World} {t : Nat} {e : Edge} :
    e ∈ path t a ↔ ∃ n, n < t ∧ nextEdge (run n a) = e := by
  rw [path_eq, List.mem_map]
  constructor
  · rintro ⟨n, hn, h⟩; exact ⟨n, List.mem_range.mp hn, h⟩
  · rintro ⟨n, hn, h⟩; exact ⟨n, List.mem_range.mpr hn, h⟩

theorem path_moved (v : Square) (a : World) (n : Nat) : path n (moved v a) = (path n a).map (arrow v) := by
  rw [path_eq, path_eq, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  rw [shifted_run, shifted_step]
  rfl

/-- The step goes to the neighbour in the direction of its heading. -/
@[expose] def Real (e : Edge) : Prop := e.dst.pos = plus e.src (unit e.dst.dir)

theorem real_path {a : World} {t : Nat} {e : Edge} (h : e ∈ path t a) : Real e := by
  obtain ⟨n, _, rfl⟩ := mem_path.mp h
  rfl

/-- The squares below the line `w`. -/
@[expose] def below (u : Axis) (w : Int) : Region := fun z => decide (u.value z < w)

/-- The mark of a step. -/
@[expose] def markE (u : Axis) (e : Edge) : Fin 4 × Int := (e.dst.dir, u.other.value e.src)

/-- The line of the axis `u` that a step crosses. -/
@[expose] def lineOf (u : Axis) (e : Edge) : Int :=
  if u.value (unit e.dst.dir) = 1 then u.value e.src + 1 else u.value e.src

theorem value_plus (u : Axis) (z v : Square) : u.value (plus z v) = u.value z + u.value v := by
  cases u <;> simp only [Axis.value, plus] <;> omega

theorem value_unit (u : Axis) (d : Fin 4) : u.value (unit d) = 1 ∨ u.value (unit d) = -1 := by
  have h : ∀ d : Fin 4, (Axis.sum.value (unit d) = 1 ∨ Axis.sum.value (unit d) = -1) ∧
      (Axis.diff.value (unit d) = 1 ∨ Axis.diff.value (unit d) = -1) := by decide
  cases u
  · exact (h d).1
  · exact (h d).2

theorem crosses_iff (u : Axis) (w : Int) (e : Edge) (r : Real e) :
    crosses (below u w) e = true ↔ lineOf u e = w := by
  have v : u.value e.dst.pos = u.value e.src + u.value (unit e.dst.dir) := by rw [r, value_plus]
  unfold crosses below lineOf
  rw [v]
  by_cases h : u.value e.src < w <;>
    by_cases h' : u.value e.src + u.value (unit e.dst.dir) < w <;>
    simp only [h, h', decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true, false_iff] <;>
    rcases value_unit u e.dst.dir with d | d <;> simp only [d] at h' ⊢ <;> simp <;> omega

theorem across_iff (a : World) (u : Axis) (w : Int) (n : Nat) :
    Across a u w n ↔ crosses (below u w) (nextEdge (run n a)) = true := by
  have next : (nextEdge (run n a)).dst.pos = (run (n + 1) a).pos := by rw [run_succ]; rfl
  unfold Across crosses below
  rw [next]
  show _ ↔ (decide (u.value (run n a).pos < w) != _) = true
  by_cases h : u.value (run n a).pos < w <;> by_cases h' : u.value (run (n + 1) a).pos < w <;> simp [h, h']

theorem mark_eq (a : World) (u : Axis) (n : Nat) : markOn a u n = markE u (nextEdge (run n a)) := by
  unfold markOn markE
  rw [run_succ]
  rfl

theorem times_eq (a : World) (u : Axis) (w : Int) (t : Nat) :
    times a u w t = ((path t a).filter (crosses (below u w))).length := by
  unfold times
  rw [path_eq, List.filter_map, List.length_map]
  refine count_congr _ _ _ fun n _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  exact across_iff a u w n

/-- The list of the crossings of a line. -/
@[expose] def list (a : World) (u : Axis) (w : Int) (t : Nat) : List (Fin 4 × Int) :=
  ((path t a).filter (crosses (below u w))).map (markE u)

theorem list_length (a : World) (u : Axis) (w : Int) (t : Nat) : (list a u w t).length = times a u w t := by
  rw [times_eq, list, List.length_map]

theorem mem_list {a : World} {u : Axis} {w : Int} {t : Nat} {m : Fin 4 × Int} :
    m ∈ list a u w t ↔ ∃ n, n < t ∧ Across a u w n ∧ markOn a u n = m := by
  unfold list
  rw [List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨he, cr⟩ := List.mem_filter.mp he
    obtain ⟨n, hn, rfl⟩ := mem_path.mp he
    exact ⟨n, hn, (across_iff a u w n).mpr cr, mark_eq a u n⟩
  · rintro ⟨n, hn, cr, rfl⟩
    exact ⟨_, List.mem_filter.mpr ⟨mem_path.mpr ⟨n, hn, rfl⟩, (across_iff a u w n).mp cr⟩, (mark_eq a u n).symm⟩

theorem path_succ (a : World) (n : Nat) : path (n + 1) a = path n a ++ [nextEdge (run n a)] := by
  rw [path_eq, path_eq, List.range_succ, List.map_append]
  rfl

/-- A step that does not cross the line leaves its list as it is. -/
theorem list_succ (a : World) (u : Axis) (w : Int) (t : Nat) (no : lineOf u (nextEdge (run t a)) ≠ w) :
    list a u w (t + 1) = list a u w t := by
  have : crosses (below u w) (nextEdge (run t a)) = false := by
    cases h : crosses (below u w) (nextEdge (run t a))
    · rfl
    · exact absurd ((crosses_iff u w (nextEdge (run t a)) rfl).mp h) no
  unfold list
  rw [path_succ, List.filter_append]
  simp [this]

theorem times_mono (a : World) (u : Axis) (w : Int) {s t : Nat} (h : s ≤ t) : times a u w s ≤ times a u w t := by
  induction t with
  | zero => rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | succ t ih =>
    rcases Nat.le_or_eq_of_le_succ h with h | h
    · refine Nat.le_trans (ih h) ?_
      rw [times_eq, times_eq, path_succ, List.filter_append, List.length_append]
      omega
    · rw [h]; exact Nat.le_refl _

/-! ## Moving along an axis -/

/-- The vector that adds `2j` to the value on the axis `u` and nothing to the other one. -/
@[expose] def along (u : Axis) (j : Int) : Square :=
  match u with
  | .sum => (j, j)
  | .diff => (j, -j)

theorem value_along (u : Axis) (j : Int) (z : Square) : u.value (plus (along u j) z) = u.value z + 2 * j := by
  cases u <;> simp only [Axis.value, plus, along] <;> omega

theorem other_along (u : Axis) (j : Int) (z : Square) : u.other.value (plus (along u j) z) = u.other.value z := by
  cases u <;> simp only [Axis.value, Axis.other, plus, along] <;> omega

theorem opp_along (u : Axis) (j : Int) : opp (along u j) = along u (-j) := by
  cases u <;> simp only [opp, along]

/-- Two squares with the same values on both axes are equal. -/
theorem same_square (u : Axis) {y z : Square} (h : u.value y = u.value z)
    (h' : u.other.value y = u.other.value z) : y = z := by
  cases u <;> simp only [Axis.value, Axis.other] at h h' <;> apply Prod.ext <;> omega

theorem crosses_arrow (u : Axis) (w j : Int) (e : Edge) :
    crosses (below u (w + 2 * j)) (arrow (along u j) e) = crosses (below u w) e := by
  simp only [crosses, below, arrow, value_along]
  have : ∀ x : Int, decide (x + 2 * j < w + 2 * j) = decide (x < w) := fun x =>
    decide_eq_decide.mpr (by omega)
  rw [this, this]

/-- A crossing is determined by its line and its mark. -/
theorem same_crossing (u : Axis) {w i : Int} {k : Nat} {e e' : Edge} (r : Real e) (r' : Real e')
    (c : crosses (below u w) e = true) (c' : crosses (below u (w + 2 * k)) e' = true)
    (m : markE u e = markE u e') : arrow (along u i) e = arrow (along u (i - k)) e' := by
  have l := (crosses_iff u w e r).mp c
  have l' := (crosses_iff u _ e' r').mp c'
  obtain ⟨src, ⟨pos, dir⟩⟩ := e
  obtain ⟨src', ⟨pos', dir'⟩⟩ := e'
  simp only [markE, Prod.mk.injEq] at m
  obtain ⟨rfl, m⟩ := m
  simp only [Real] at r r'
  subst r r'
  unfold lineOf at l l'
  dsimp only at l l'
  have square : plus (along u i) src = plus (along u (i - k)) src' := by
    refine same_square u ?_ ?_
    · rw [value_along, value_along]
      by_cases h : u.value (unit dir) = 1
      · rw [case_yes h] at l l'; omega
      · rw [case_no h] at l l'; omega
    · rw [other_along, other_along, m]
  have assoc : ∀ a b c : Square, plus a (plus b c) = plus (plus a b) c := by
    intro a b c
    apply Prod.ext <;> simp only [plus] <;> omega
  simp only [arrow, assoc, square]

theorem same_words (u : Axis) {w i : Int} {k : Nat} : ∀ L L' : List Edge,
    (∀ e ∈ L, Real e ∧ crosses (below u w) e = true) →
    (∀ e ∈ L', Real e ∧ crosses (below u (w + 2 * k)) e = true) → L.map (markE u) = L'.map (markE u) →
    L.map (arrow (along u i)) = L'.map (arrow (along u (i - k))) := by
  intro L
  induction L with
  | nil =>
    intro L' _ _ h
    cases L' with
    | nil => rfl
    | cons e L' => simp at h
  | cons e L ih =>
    intro L' hL hL' h
    cases L' with
    | nil => simp at h
    | cons e' L' =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      have a := hL e List.mem_cons_self
      have b := hL' e' List.mem_cons_self
      exact ⟨same_crossing u a.1 b.1 a.2 b.2 h.1,
        ih L' (fun x hx => hL x (List.mem_cons_of_mem _ hx)) (fun x hx => hL' x (List.mem_cons_of_mem _ hx)) h.2⟩

/-! ## The start without the strip -/

/-- The part below the line `w` moves by `i`, the part above it by `i - k`. -/
@[expose] def part (u : Axis) (w : Int) (k : Nat) (i : Int) (z : Square) : Int :=
  if u.value z < w then i else i - k

/-- The start without the strip `w ≤ value < w + 2k`. -/
@[expose] def removed (S : List Square) (u : Axis) (w : Int) (k : Nat) (i : Int) : List Square :=
  S.map fun z => plus (along u (part u w k i z)) z

/-- What the strip has to satisfy: it is free, and `i` is chosen so that the ant does not move. -/
structure Strip (S : List Square) (u : Axis) (w : Int) (k : Nat) (i : Int) : Prop where
  wide : 0 < k
  free : ∀ c, Occupied S u c → c < w ∨ w + 2 * k ≤ c
  ant : (0 < w ∧ i = 0) ∨ (w + 2 * k ≤ 0 ∧ i = k)

/-- A step that begins outside of the strip. -/
@[expose] def out (u : Axis) (w : Int) (k : Nat) (e : Edge) : Bool :=
  decide (u.value e.src < w) || decide (w + 2 * k ≤ u.value e.src)

/-- Where the step goes. -/
@[expose] def image (u : Axis) (w : Int) (k : Nat) (i : Int) (e : Edge) : Edge :=
  arrow (along u (part u w k i e.src)) e

theorem same_world {a b : World} (pos : a.pos = b.pos) (dir : a.dir = b.dir)
    (black : ∀ z, a.black z = b.black z) : a = b := by
  cases a
  cases b
  simp only at pos dir black
  rw [pos, dir, funext black]

theorem mem_removed {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int} (s : Strip S u w k i)
    (z : Square) : z ∈ removed S u w k i ↔
      if u.value z < w + 2 * i then plus (along u (-i)) z ∈ S else plus (along u (-(i - k))) z ∈ S := by
  have back : ∀ (j : Int) (z : Square), plus (along u (-j)) (plus (along u j) z) = z := by
    intro j z
    rw [← opp_along, cancelA]
  have back' : ∀ (j : Int) (z : Square), plus (along u j) (plus (along u (-j)) z) = z := by
    intro j z
    rw [← opp_along, cancelB]
  unfold removed
  rw [List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have := s.free _ (Or.inr ⟨y, hy, rfl⟩)
    unfold part
    rw [value_along]
    by_cases h : u.value y < w
    · rw [case_yes h, case_yes (show u.value y + 2 * i < w + 2 * i by omega), back]
      exact hy
    · rw [case_no h, case_no (show ¬u.value y + 2 * (i - k) < w + 2 * i by omega), back]
      exact hy
  · intro h
    by_cases l : u.value z < w + 2 * i
    · rw [case_yes l] at h
      have v := value_along u (-i) z
      exact ⟨_, h, by unfold part; rw [case_yes (by omega), back']⟩
    · rw [case_no l] at h
      have v := value_along u (-(i - k)) z
      exact ⟨_, h, by unfold part; rw [case_no (by omega), back']⟩

theorem value_zero (u : Axis) : u.value ((0 : Int), (0 : Int)) = 0 := by cases u <;> rfl

theorem along_zero (u : Axis) : along u 0 = (0, 0) := by cases u <;> rfl

theorem plus_zero (z : Square) : plus z (0, 0) = z := by simp [plus]

/-- The start without the strip is glued from two copies of the old one. -/
theorem removed_start {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int} (s : Strip S u w k i) :
    paste (below u (w + 2 * i)) (moved (along u i) (start S)) (moved (along u (i - k)) (start S)) =
      start (removed S u w k i) := by
  have wide := s.wide
  have va : u.value (along u i) = 2 * i := by
    have := value_along u i (0, 0)
    rwa [plus_zero, value_zero, Int.zero_add] at this
  apply same_world
  · show Pose.pos (if below u (w + 2 * i) (plus (along u i) (0, 0)) = true then _ else _) = _
    unfold below
    rw [plus_zero, va]
    rcases s.ant with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [case_yes (decide_eq_true (by omega))]
      show plus (along u 0) (0, 0) = (0, 0)
      rw [along_zero]; rfl
    · rw [case_no (by rw [decide_eq_true_eq]; omega)]
      show plus (along u ((k : Int) - k)) (0, 0) = (0, 0)
      rw [Int.sub_self, along_zero]; rfl
  · show Pose.dir (if below u (w + 2 * i) (plus (along u i) (0, 0)) = true then _ else _) = _
    split <;> rfl
  · intro z
    have m := mem_removed s z
    show (if below u (w + 2 * i) z = true then decide (plus (opp (along u i)) z ∈ S)
      else decide (plus (opp (along u (i - k))) z ∈ S)) = decide (z ∈ removed S u w k i)
    rw [opp_along, opp_along]
    unfold below
    by_cases l : u.value z < w + 2 * i
    · rw [case_yes l] at m
      rw [case_yes (decide_eq_true l)]
      exact decide_eq_decide.mpr m.symm
    · rw [case_no l] at m
      rw [case_no (by rw [decide_eq_true_eq]; exact l)]
      exact decide_eq_decide.mpr m.symm

/-! ## The steps of the new walk -/

theorem report {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int} (s : Strip S u w k i) (t : Nat)
    (same : list (start S) u w t = list (start S) u (w + 2 * k) t) :
    ∃ t', Report (below u (w + 2 * i)) (moved (along u i) (start S)) (moved (along u (i - k)) (start S)) t t t' := by
  have wide := s.wide
  have wa : ∀ e, crosses (below u (w + 2 * i)) (arrow (along u i) e) = crosses (below u w) e :=
    crosses_arrow u w i
  have wb : ∀ e, crosses (below u (w + 2 * i)) (arrow (along u (i - k)) e) = crosses (below u (w + 2 * k)) e := by
    intro e
    have := crosses_arrow u (w + 2 * k) (i - k) e
    rwa [show w + 2 * (k : Int) + 2 * (i - k) = w + 2 * i by omega] at this
  apply stitch
  · show below u (w + 2 * i) (plus (along u i) (0, 0)) = below u (w + 2 * i) (plus (along u (i - k)) (0, 0))
    unfold below
    rw [value_along, value_along, value_zero]
    apply decide_eq_decide.mpr
    rcases s.ant with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> omega
  · unfold word
    rw [path_moved, path_moved, List.filter_map, List.filter_map]
    rw [show crosses (below u (w + 2 * i)) ∘ arrow (along u i) = _ from funext wa,
      show crosses (below u (w + 2 * i)) ∘ arrow (along u (i - k)) = _ from funext wb]
    refine same_words u (w := w) _ _ ?_ ?_ same
    · intro e he
      exact ⟨real_path (List.mem_filter.mp he).1, (List.mem_filter.mp he).2⟩
    · intro e he
      exact ⟨real_path (List.mem_filter.mp he).1, (List.mem_filter.mp he).2⟩

/-- The steps of the glued walk, counted. -/
theorem report_steps {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int} (s : Strip S u w k i) {t t' : Nat}
    (r : Report (below u (w + 2 * i)) (moved (along u i) (start S)) (moved (along u (i - k)) (start S)) t t t')
    (P : Edge → Bool) : ((path t' (start (removed S u w k i))).filter P).length =
      ((path t (start S)).filter fun e => out u w k e && P (image u w k i e)).length := by
  have wide := s.wide
  have := glue_count r.edges P
  rw [removed_start s, path_moved, path_moved, List.filter_map, List.filter_map, List.length_map,
    List.length_map] at this
  rw [this]
  apply count_parts
  intro e _
  show _ ∧ _
  have va : below u (w + 2 * i) (arrow (along u i) e).src = decide (u.value e.src < w) := by
    show decide (u.value (plus (along u i) e.src) < w + 2 * i) = _
    rw [value_along]
    exact decide_eq_decide.mpr (by omega)
  have vb : below u (w + 2 * i) (arrow (along u (i - k)) e).src = decide (u.value e.src < w + 2 * k) := by
    show decide (u.value (plus (along u (i - k)) e.src) < w + 2 * i) = _
    rw [value_along]
    exact decide_eq_decide.mpr (by omega)
  simp only [Function.comp_apply, va, vb]
  unfold out image part
  by_cases h : u.value e.src < w
  · have h' : u.value e.src < w + 2 * k := by omega
    have h'' : ¬w + 2 * (k : Int) ≤ u.value e.src := by omega
    simp [h, h', h'']
  · by_cases h' : u.value e.src < w + 2 * k
    · have h'' : ¬w + 2 * (k : Int) ≤ u.value e.src := by omega
      simp [h, h', h'']
    · have h'' : w + 2 * (k : Int) ≤ u.value e.src := by omega
      simp [h, h', h'']

/-- **The strip lemma for a finite time, any axis, the ant on any side.** If the two lines have the
same list in the first `t` steps, then the first `t'` steps of the start without the strip are the
steps of the old walk that begin outside of the strip, moved with their sides. -/
theorem steps {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int} (s : Strip S u w k i) (t : Nat)
    (same : list (start S) u w t = list (start S) u (w + 2 * k) t) :
    ∃ t', ∀ P : Edge → Bool, ((path t' (start (removed S u w k i))).filter P).length =
      ((path t (start S)).filter fun e => out u w k e && P (image u w k i e)).length := by
  obtain ⟨t', r⟩ := report s t same
  exact ⟨t', report_steps s r⟩

/-! ## The end of the new walk -/

theorem reads_moved (v : Square) (a : World) (n : Nat) : reads (moved v a) n = reads a n := by
  unfold reads
  rw [shifted_run]
  show (run n a).black (plus (opp v) (plus v (run n a).pos)) = _
  rw [cancelA]

theorem side_stays {a : World} {u : Axis} {w : Int} {t : Nat} (quiet : ∀ n, t ≤ n → ¬Across a u w n) (j : Nat) :
    (u.value (run (t + j) a).pos < w ↔ u.value (run t a).pos < w) := by
  induction j with
  | zero => exact Iff.rfl
  | succ j ih =>
    have := Classical.not_not.mp (quiet (t + j) (Nat.le_add_right t j))
    exact this.symm.trans ih

/-- If the two lines are not crossed any more, then both walks have the same end. -/
theorem same_end {S : List Square} {u : Axis} {w : Int} {k : Nat} {i : Int} (s : Strip S u w k i) (t : Nat)
    (same : list (start S) u w t = list (start S) u (w + 2 * k) t)
    (quiet : ∀ n, t ≤ n → ¬Across (start S) u w n) (quiet' : ∀ n, t ≤ n → ¬Across (start S) u (w + 2 * k) n) :
    Highway (start S) ↔ Highway (start (removed S u w k i)) := by
  obtain ⟨t', r⟩ := report s t same
  have wide := s.wide
  have pa : ∀ j, below u (w + 2 * i) (run (t + j) (moved (along u i) (start S))).pos =
      decide (u.value (run (t + j) (start S)).pos < w) := by
    intro j
    rw [shifted_run]
    show decide (u.value (plus (along u i) (run (t + j) (start S)).pos) < w + 2 * i) = _
    rw [value_along]
    exact decide_eq_decide.mpr (by omega)
  have pb : ∀ j, below u (w + 2 * i) (run (t + j) (moved (along u (i - k)) (start S))).pos =
      decide (u.value (run (t + j) (start S)).pos < w + 2 * k) := by
    intro j
    rw [shifted_run]
    show decide (u.value (plus (along u (i - k)) (run (t + j) (start S)).pos) < w + 2 * i) = _
    rw [value_along]
    exact decide_eq_decide.mpr (by omega)
  have sides := r.side
  rw [show t = t + 0 from rfl, pa, pb] at sides
  rw [← removed_start s]
  by_cases h : u.value (run t (start S)).pos < w
  · have park : Park (below u (w + 2 * i)) (moved (along u i) (start S)) t true := by
      intro j
      rw [pa]
      exact decide_eq_true ((side_stays quiet j).mpr h)
    refine Parallel.both (m := t) (n := t') (v := along u i) (fun j => ?_) reference_period
    obtain ⟨p, q⟩ := r.atA park j
    rw [p, q, reads_moved, shifted_run]
    exact ⟨rfl, rfl⟩
  · have h' : ¬u.value (run t (start S)).pos < w + 2 * k := by
      intro yes
      exact h (of_decide_eq_true (sides.trans (decide_eq_true yes)))
    have park : Park (below u (w + 2 * i)) (moved (along u (i - k)) (start S)) t false := by
      intro j
      rw [pb]
      exact decide_eq_false fun yes => h' ((side_stays quiet' j).mp yes)
    refine Parallel.both (m := t) (n := t') (v := along u (i - k)) (fun j => ?_) reference_period
    obtain ⟨p, q⟩ := r.atB park j
    rw [p, q, reads_moved, shifted_run]
    exact ⟨rfl, rfl⟩

end ThinWalks.Removal
