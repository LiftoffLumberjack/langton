module

public import AntSurgery.ListFacts
public import AntSurgery.Example
import all AntSurgery.ListFacts
import all AntSurgery.Example
import all AntSurgery.Facts
import AntSurgery.Walk

/-!
# A gap with equal lists, checked to the end

The ant enters the black squares `(0, 2)` and `(-10, 9)` at the steps 84 and 607, and it is on the highway from step 660 on. Between the two
squares lies the strip `10 ≤ y - x < 14`. It is not clean: the ant walks there before it finds its first highway, and after the second
square it comes back once more. But its two lines are crossed 33 times each, in the same way. So the facts of `ListFacts.lean` hold, and
**every start with the squares `(0, 2)` and `(-8 - 2m, 7 + 2m)` ends on the highway**.

At the first visit to the second square these two lines have not been crossed equally often, but the lines 9 and 13 have, 31 times each.
With them the new squares of all these starts are known as well.

The steps are computed by the kernel as in `Example.lean`, on 973 steps of one walk.
-/

namespace AntSurgery.ListExample

open Walk Sides Trail Grid Example

/-- The crossings of a line in the first `n` steps, read from the film, the last one first. -/
def marks (A : Nat) (s t l : Int) (n : Nat) : List (Nat × Int) :=
  Nat.rec [] (fun i ih => cond (decide (along s t (spot A i) < l) == decide (along s t (spot A (i + 1)) < l)) ih
    ((face A (i + 1), along s (-t) (spot A i)) :: ih)) n

theorem marks_list {S : List Square} {N A : Nat} (film : Filmed S N A) (s t l : Int) (n : Nat) (hn : n ≤ N) :
    marks A s t l n = (crossingsAlong (start S) s t l n).reverse.map fun e => (e.1.val, e.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [list_succ, List.reverse_append, List.map_append, ← ih (by omega)]
    show cond _ (marks A s t l n) (_ :: marks A s t l n) = _
    have a := film.pos n (by omega)
    have b := film.pos (n + 1) hn
    have d := film.dir (n + 1) hn
    rw [← a, ← b, ← d]
    by_cases h : CrossesAlong (start S) s t l n
    · rw [case_yes h]
      have : (decide (along s t (run n (start S)).pos < l) == decide (along s t (run (n + 1) (start S)).pos < l)) = false := by
        rw [beq_eq_false_iff_ne]
        exact fun e => h (decide_eq_decide.mp e)
      rw [this]
      rfl
    · rw [case_no h]
      have : (decide (along s t (run n (start S)).pos < l) == decide (along s t (run (n + 1) (start S)).pos < l)) = true := by
        rw [beq_iff_eq]
        exact decide_eq_decide.mpr (Classical.not_not.mp h)
      rw [this]
      rfl

theorem marks_same {S : List Square} {N A : Nat} (film : Filmed S N A) {s t l l' : Int} {n : Nat} (hn : n ≤ N)
    (same : marks A s t l n = marks A s t l' n) :
    crossingsAlong (start S) s t l n = crossingsAlong (start S) s t l' n := by
  rw [marks_list film s t l n hn, marks_list film s t l' n hn] at same
  have back : ∀ L : List (Fin 4 × Int), (L.reverse.map fun e => (e.1.val, e.2)).reverse.map (fun e => (Fin.ofNat 4 e.1, e.2)) = L := by
    intro L
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    refine (List.map_congr_left fun e _ => ?_).trans (List.map_id L)
    exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt e.1.isLt)) rfl
  rw [← back (crossingsAlong (start S) s t l n), same, back]

/-! ## The walk -/

/-- The walk is on the highway from step 660 on. -/
def way : Finish := ⟨660, 6, 0⟩

def check (A : Nat) : Bool :=
  every 973 (fun j => fits (shotX (shot A j)) (shotY (shot A j))) && (ends [(0, 2), (-10, 9)] way A &&
  (every 104 (fun i => decide (14 ≤ along (-1) 1 (spot A (660 + i)))) &&
  ((decide (marks A (-1) 1 10 660 = marks A (-1) 1 14 660) && decide (marks A (-1) 1 9 660 = marks A (-1) 1 13 660)) &&
  (((decide (spot A 84 = (0, 2)) && decide (spot A 607 = (-10, 9))) && every 607 (fun n => decide (spot A n ≠ (-10, 9)))) &&
  (decide ((marks A (-1) 1 9 607).length = (marks A (-1) 1 13 607).length) &&
  (decide (along (-1) 1 (spot A 651) = 13) &&
  (decide (spot A 651 ≠ plus (spot A 547) (-2, 2)) && decide (spot A 651 ≠ plus (spot A 547) (2, -2)))))))))

theorem checked : after (film 972 64 64 0 (paint [(64, 66), (54, 73)])) check = true := by decide +kernel

theorem checks : ∃ A, Filmed [(0, 2), (-10, 9)] 972 A ∧ check A = true := by
  have ok := checked
  rw [after_eq] at ok
  have fine := ok
  unfold check at fine
  rw [Bool.and_eq_true] at fine
  exact ⟨_, filmed (paint_shows [(64, 66), (54, 73)] (by decide)) fine.1, ok⟩

/-! ## The facts -/

theorem valid : way.Valid [(0, 2), (-10, 9)] := by
  obtain ⟨A, film, ok⟩ := checks
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  exact ends_valid film (by decide) ok.2.1

/-- The last highway does not cross the lines up to 14. -/
theorem clear (l : Int) (hl : l ≤ 14) : way.Clear [(0, 2), (-10, 9)] 0 (-1) 1 l := by
  obtain ⟨A, film, ok⟩ := checks
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  refine Or.inr ⟨by decide, fun i hi => ?_⟩
  have e : way.atStep [(0, 2), (-10, 9)] (0 + i) = spot A (660 + i) := by
    rw [Nat.zero_add]
    exact film.pos (660 + i) (by omega)
  rw [e]
  have : 14 ≤ along (-1) 1 (spot A (660 + i)) := of_decide_eq_true (every_true ok.2.2.1 i hi)
  omega

public section

/-- The strip with the lines `w` and `w + 4`, as a part of its own. -/
@[expose] def gap (w : Int) : Gap := { s := -1, t := 1, line := w, width := 1, low := w, high := w + 4 }

/-- The end of the walk. -/
@[expose] def halt : Halt := ⟨⟨660, 6, 0⟩, 0⟩

theorem lists (w : Int) (which : w = 10 ∨ w = 9) : ListFacts [(0, 2), (-10, 9)] halt (gap w) := by
  refine ⟨⟨Or.inr rfl, Or.inl rfl⟩, ?_, ⟨Int.le_refl _, Int.le_refl _⟩, ?_, fun l hl => clear l ?_, ?_⟩
  · show 0 < w
    omega
  · intro y hy on
    have on : w ≤ along (-1) 1 y ∧ along (-1) 1 y < w + 4 := on
    rcases List.mem_cons.mp hy with rfl | hy
    · have : along (-1) 1 (0, 2) = 2 := by decide
      omega
    · obtain rfl : y = (-10, 9) := by simpa using hy
      have : along (-1) 1 (-10, 9) = 19 := by decide
      omega
  · have hl : l ∈ [w, w, w + 4 * (1 : Nat), w + 4] := hl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    omega
  · obtain ⟨A, film, ok⟩ := checks
    unfold check at ok
    simp only [Bool.and_eq_true] at ok
    rcases which with rfl | rfl
    · exact marks_same film (n := 660) (by decide) (of_decide_eq_true ok.2.2.2.1.1)
    · exact marks_same film (n := 660) (by decide) (of_decide_eq_true ok.2.2.2.1.2)

/-- **The facts hold** for `(0, 2)` and `(-10, 9)`, with the lines 10 and 14 and with the lines 9 and 13. -/
theorem facts (w : Int) (which : w = 10 ∨ w = 9) : NodeFacts [(0, 2), (-10, 9)] halt [gap w] :=
  ⟨valid, by simpa using Or.inl (lists w which), by simp⟩

/-- The strip with the lines 10 and 14 is not clean: after 651 steps, behind the second square, the ant is on the value 13 and not on a
highway. -/
theorem not_clean : ¬RepeatsAlong (start [(0, 2), (-10, 9)]) (-1) 1 13 := by
  obtain ⟨A, film, ok⟩ := checks
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_, _, _, _, _, _, on, one, two⟩ := ok
  intro clean
  obtain ⟨_, σ, sign, move⟩ := clean 651 (by rw [film.pos _ (by decide)]; exact of_decide_eq_true on)
  have move := move 547 (by decide) (by decide)
  rw [film.pos _ (by decide), film.pos _ (by decide)] at move
  rcases sign with rfl | rfl
  · exact of_decide_eq_true one move
  · exact of_decide_eq_true two move

/-- **An infinite family.** Every start with the two squares `(0, 2)` and `(-8 - 2m, 7 + 2m)` ends on the highway. -/
theorem family (m : Nat) : Highway (start [(0, 2), (-8 - 2 * (m : Int), 7 + 2 * (m : Int))]) := by
  have := (facts 10 (Or.inl rfl)).highway [((gap 10).toBand, m)] rfl
  have a : place [((gap 10).toBand, m)] (0, 2) = (0, 2) := by
    show plus (0, 2) (periods (-1) 1 (if (10 : Int) ≤ along (-1) 1 (0, 2) then _ else 0)) = _
    rw [case_no (by decide)]
    rfl
  have b : place [((gap 10).toBand, m)] (-10, 9) = (-8 - 2 * (m : Int), 7 + 2 * (m : Int)) := by
    show plus (-10, 9) (periods (-1) 1 (if (10 : Int) ≤ along (-1) 1 (-10, 9) then ((m : Int) - 1) * (1 : Nat) else 0)) = _
    rw [case_yes (by decide)]
    refine Prod.ext ?_ ?_
    · show -10 + 2 * (-1) * (((m : Int) - 1) * (1 : Nat)) = _
      omega
    · show 9 + 2 * 1 * (((m : Int) - 1) * (1 : Nat)) = _
      omega
  have e : varied [(0, 2), (-10, 9)] [((gap 10).toBand, m)] = [(0, 2), (-8 - 2 * (m : Int), 7 + 2 * (m : Int))] := by
    show [place _ _, place _ _] = _
    rw [a, b]
  rwa [e] at this

/-- At the first visit to the second square, step 607, the lines 9 and 13 have been crossed equally often. -/
theorem last : LastFacts [(0, 2), (-10, 9)] 607 [gap 9] := by
  obtain ⟨A, film, ok⟩ := checks
  unfold check at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨_, _, _, _, ⟨⟨one, two⟩, before⟩, even, _⟩ := ok
  refine ⟨⟨fun z hz => ?_, fun n hn => ⟨(-10, 9), by simp, fun i hi => ?_⟩⟩, fun g hg => ?_⟩
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨84, by decide, by rw [film.pos _ (by decide)]; exact of_decide_eq_true one⟩
    · obtain rfl : z = (-10, 9) := by simpa using hz
      exact ⟨607, Nat.le_refl _, by rw [film.pos _ (by decide)]; exact of_decide_eq_true two⟩
  · rw [film.pos _ (by omega)]
    exact of_decide_eq_true (every_true before i (by omega))
  · obtain rfl : g = gap 9 := by simpa using hg
    have even := of_decide_eq_true even
    rw [marks_list film (-1) 1 9 607 (by decide), marks_list film (-1) 1 13 607 (by decide), List.length_map, List.length_map,
      List.length_reverse, List.length_reverse] at even
    exact even

/-- **The new squares of the family.** They are the copies of the new squares of `(0, 2)` and `(-10, 9)`. -/
theorem decides (m : Nat) : Decides [(0, 2), (-10, 9)] [((gap 9).toBand, m)] :=
  (facts 9 (Or.inr rfl)).decides last [((gap 9).toBand, m)] rfl

end

end AntSurgery.ListExample
