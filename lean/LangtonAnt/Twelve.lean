/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Spiral

/-!
# Twelve black squares with nonperiodic turns

The start is due to Peiyuan Cai. The source revision is dated 2026-12-24 UTC.
Repository Peiyuan-Cai/langton-ant-spiral-12.
Revision `39e149170ce509d43ac79f6d2d5a4767aa42a531`.
File `lean/Counterexample.lean`, lines 1488 to 1519.
The certificate below uses the double-lap test of `LangtonAnt.Spiral`.
The ant faces north at the origin. L means black and R means white.
At move 17157 the first certified lap begins. It has 14 walls and 4504 reads.
Each new lap adds 512 reads. A successful check proves that the true turns never settle into
a repeating word. The specified entry time need not be the earliest possible.
-/

@[expose] public section

namespace LangtonAnt.Examples

local notation "squares12" =>
  ([(-2, 1), (1, 9), (1, 11), (2, -11), (2, -3),
    (2, 0), (2, 11), (3, -10), (4, 10), (9, -2),
    (9, 4), (11, -1)] : List Square)

/-- The 12-square board of Peiyuan Cai, with the ant at the origin facing north. -/
def twelve : Finset Square := List.toFinset squares12

/-- The displayed board has 12 distinct black squares. -/
theorem card_twelve : twelve.card = 12 := by decide +kernel

private def route12 : Spiral :=
  ⟨17157, ⟨-24, 18, -13, 25⟩, [
    ⟨5, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR")⟩,
    ⟨6, 1, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨4, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR")⟩,
    ⟨8, 1, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨10, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLR" ++
        "LRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 1, Spiral.letters
      ("RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR")⟩,
    ⟨4, 1, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLL" ++
        "RRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLL" ++
        "LLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 1, Spiral.letters
      ("RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR")⟩,
    ⟨5, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRR" ++
        "RRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRR" ++
        "LRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨5, 1, Spiral.letters
      ("RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR")⟩,
    ⟨7, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRR" ++
        "RRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRR" ++
        "LRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨12, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLL" ++
        "RRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLL" ++
        "LLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR")⟩,
    ⟨4, 1, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLR" ++
        "LRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩]⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the finite walk and every track of the first double lap.
private theorem check12 : route12.check squares12 = true := by decide +kernel

/-- The ant on the 12-square board of Peiyuan Cai has no eventual turn period.
The finite certificate is checked with `decide +kernel`. A Lean 4.37.1 build of this file
took 46.72 seconds on one processor core, including that computation. -/
theorem twelve_not_eventuallyPeriodic : ¬ EventuallyPeriodic (start twelve) := by
  exact Spiral.not_eventuallyPeriodic_toFinset route12 squares12 check12

end LangtonAnt.Examples
