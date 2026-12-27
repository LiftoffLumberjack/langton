module

public import AntSurgery.Sheets
public import AntSurgery.NodeExample

/-!
# A ray of the highway in a node

The start with the one square (0, 2), and a next square on the last highway: (-8, 7), (-10, 9), (-12, 11), … All these starts lie in the
node of `NodeExample.lean`. One patch and the points 0, …, `B + U - 1` prove it for all periods.
-/

set_option autoImplicit false

namespace AntSurgery.SheetExample

public section

@[expose] def one : Node := ⟨[(0, 2)], [], [], []⟩

@[expose] def ray : Sheet 1 := one.family ([(0, 2)] ++ [(-8, 7)]) [] [rayGap (-8, 7) (-2, 2)]

@[expose] def patch : Patch 1 := ⟨0, [(0, 2), (-10, 9)], [], [⟨-1, [0]⟩], ⟨fun _ => 0, fun _ => 1, []⟩⟩

theorem covered : ray.Covered [(NodeExample.node, .lists ListExample.halt 607)] [patch] (fun _ => 0) (fun _ => 1) := by decide

/-- One period less is not in the node, and the check finds it. -/
theorem not_covered : ¬(one.family ([(0, 2)] ++ [(-6, 5)]) [] [rayGap (-6, 5) (-2, 2)]).Covered
    [(NodeExample.node, .lists ListExample.halt 607)]
    [{ patch with rest := [⟨-2, [0]⟩] }] (fun _ => 0) (fun _ => 1) := by decide

end

end AntSurgery.SheetExample
