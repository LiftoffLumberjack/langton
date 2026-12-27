module

public import AntSurgery.NodeTree
public import AntSurgery.ListExample
import AntSurgery.Walk

/-!
# A settled node

The start of `ListExample.lean` as a node: its gap may lose one period or win any number. So settled nodes with
a gap exist, and the end of the walk for the whole family follows from the general theorem.
-/

namespace AntSurgery.NodeExample

public section

@[expose] def node : Node where
  squares := [(0, 2), (-10, 9)]
  free := []
  rest := [{ s := -1, t := 1, low := 10, high := 14, unit := 1, loss := 1, line := fun _ => 10 }]
  limits := []

theorem settled : node.Settled (.lists ListExample.halt 607) := by
  refine ⟨by decide, rfl, (node.all_kinds_rest rfl _).mp fun b hb => ?_⟩
  have two : b = [0] ∨ b = [-1] := by
    have : choices node.rest = [[0], [-1]] := by decide
    rw [this] at hb
    simpa using hb
  have facts := ListExample.facts 10 (Or.inl rfl)
  rcases two with rfl | rfl <;> exact facts

/-- Every start of the node: the gap has got `d` periods, `d ≥ -1`. -/
theorem family (d : Int) (hd : -1 ≤ d) : Highway (start [(0, 2), (-10 - 2 * d, 9 + 2 * d)]) := by
  refine settled.highway _ ⟨[], [d], ⟨⟨rfl, rfl⟩, by simp [node], ?_, by simp [node]⟩, .of_eq ?_⟩
  · intro p hp
    obtain rfl : p = (node.rest.head (by decide), d) := by simpa [node] using hp
    exact ⟨⟨d, (Int.one_mul d).symm⟩, hd⟩
  · show _ = [stretch [(_, d)] (0, 2), stretch [(_, d)] (-10, 9)]
    have one : (if (14 : Int) ≤ along (-1) 1 (0, 2) then d else 0) = 0 := Walk.case_no (by decide)
    have two : (if (14 : Int) ≤ along (-1) 1 (-10, 9) then d else 0) = d := Walk.case_yes (by decide)
    show _ = [plus (0, 2) (periods (-1) 1 (if (14 : Int) ≤ _ then d else 0)), plus (-10, 9) (periods (-1) 1 (if (14 : Int) ≤ _ then d else 0))]
    rw [one, two]
    unfold plus periods
    simp only [List.cons.injEq, Prod.mk.injEq, and_true]
    omega

end

end AntSurgery.NodeExample
