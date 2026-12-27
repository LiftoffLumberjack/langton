/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Spiral

/-!
# Ten black squares with nonperiodic turns

The start is due to offroad-ant. The source revision is dated 2026-12-25 UTC.
Repository gtjmpaamgdgtpdj/langton-ant-97.
Revision `5bd8609806adae34366b9140258bb1c825d2e5fa`, `ten/Langton10_1.lean`.
The certificate below uses the double-lap test of `LangtonAnt.Spiral`.
The ant faces north at the origin. L means black and R means white.
At move 7146 the first certified lap begins. It has 10 walls and 3048 reads.
Each new lap adds 512 reads. A successful check proves that the true turns never settle into
a repeating word. The specified entry time need not be the earliest possible.
-/

@[expose] public section

namespace LangtonAnt.Examples

local notation "squares10" =>
  ([(-2, 1), (0, 6), (1, 7), (2, 0), (3, 3),
    (3, 9), (6, 5), (7, 1), (9, -2), (11, -3)] : List Square)

/-- The 10-square board of offroad-ant, with the ant at the origin facing north. -/
def ten : Finset Square := List.toFinset squares10

/-- The displayed board has 10 distinct black squares. -/
theorem card_ten : ten.card = 10 := by decide +kernel

private def route10 : Spiral :=
  ⟨7146, ⟨-12, 2, -5, 13⟩, [
    ⟨4, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLR" ++
        "LRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨3, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR")⟩,
    ⟨2, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRR" ++
        "RRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRR" ++
        "LRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨7, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRR" ++
        "RRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRR" ++
        "LRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLL" ++
        "RRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLL" ++
        "LLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLL" ++
        "RRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLL" ++
        "LLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨4, 1, Spiral.letters
      ("RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR")⟩,
    ⟨3, 1, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨9, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLR" ++
        "LRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩]⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the finite walk and every track of the first double lap.
private theorem check10 : route10.check squares10 = true := by decide +kernel

/-- The ant on the 10-square board of offroad-ant has no eventual turn period.
The finite certificate is checked with `decide +kernel`. A Lean 4.37.1 build of this file
took 27.17 seconds on one processor core, including that computation. -/
theorem ten_not_eventuallyPeriodic : ¬ EventuallyPeriodic (start ten) := by
  exact Spiral.not_eventuallyPeriodic_toFinset route10 squares10 check10

end LangtonAnt.Examples
