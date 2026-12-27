/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Spiral

/-!
# Eleven black squares with nonperiodic turns

The start is due to offroad-ant. The source revision is dated 2026-12-25 UTC.
Repository gtjmpaamgdgtpdj/langton-ant-97.
Revision `5bd8609806adae34366b9140258bb1c825d2e5fa`, `ten/Langton11_1.lean`.
The certificate below uses the double-lap test of `LangtonAnt.Spiral`.
The ant faces north at the origin. L means black and R means white.
At move 10785 the first certified lap begins. It has 10 walls and 3656 reads.
Each new lap adds 512 reads. A successful check proves that the true turns never settle into
a repeating word. The specified entry time need not be the earliest possible.
-/

@[expose] public section

namespace LangtonAnt.Examples

local notation "squares11" =>
  ([(-2, 1), (0, 6), (1, 7), (2, 0), (3, 3),
    (3, 9), (6, 5), (7, 1), (17, -2), (17, 4),
    (22, -5)] : List Square)

/-- The 11-square board of offroad-ant, with the ant at the origin facing north. -/
def eleven : Finset Square := List.toFinset squares11

/-- The displayed board has 11 distinct black squares. -/
theorem card_eleven : eleven.card = 11 := by decide +kernel

private def route11 : Spiral :=
  ⟨10785, ⟨-17, 10, -9, 17⟩, [
    ⟨3, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRR" ++
        "RRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRR" ++
        "LRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨9, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRR" ++
        "RRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRR" ++
        "LRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨8, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLL" ++
        "RRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLL" ++
        "LLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨8, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLL" ++
        "RRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLL" ++
        "LLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨5, 1, Spiral.letters
      ("RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR")⟩,
    ⟨4, 1, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨11, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨8, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLR" ++
        "LRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨8, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLR" ++
        "LRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨5, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR")⟩]⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the finite walk and every track of the first double lap.
private theorem check11 : route11.check squares11 = true := by decide +kernel

/-- The ant on the 11-square board of offroad-ant has no eventual turn period.
The finite certificate is checked with `decide +kernel`. A Lean 4.37.1 build of this file
took 35.82 seconds on one processor core, including that computation. -/
theorem eleven_not_eventuallyPeriodic : ¬ EventuallyPeriodic (start eleven) := by
  exact Spiral.not_eventuallyPeriodic_toFinset route11 squares11 check11

end LangtonAnt.Examples
