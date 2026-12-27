/-
Copyright (c) 2026 Bartosz Naskręcki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bartosz Naskręcki
-/
module

public import LangtonAnt.Spiral

/-!
# Nine black squares with nonperiodic turns

The start is due to Bartosz Naskręcki. The source revision is dated 2026-12-26 UTC.
Repository nasqret/langton.
Revision `00fe70d37c6fded5838f0c858be9eaf37288a2ab`, `data/certificates/9.json`.
An earlier Lean proof is by Henrique Balieiro.
Repository henriquebalieiro/langton-ant-10-squares.
Revision `ff328873bd711e680970c717c980e42efec82fe5`, `lean/Naskrecki9.lean`.
The certificate below uses the double-lap test of `LangtonAnt.Spiral`.
The ant faces north at the origin. L means black and R means white.
At move 10091 the first certified lap begins. It has 10 walls and 3504 reads.
Each new lap adds 512 reads. A successful check proves that the true turns never settle into
a repeating word. The specified entry time need not be the earliest possible.
-/

@[expose] public section

namespace LangtonAnt.Examples

local notation "squares9" =>
  ([(-2, 1), (2, 7), (3, 4), (3, 14), (4, 4),
    (4, 7), (4, 11), (5, 5), (5, 8)] : List Square)

/-- The 9-square board of Bartosz Naskręcki, with the ant at the origin facing north. -/
def nine : Finset Square := List.toFinset squares9

/-- The displayed board has 9 distinct black squares. -/
theorem card_nine : nine.card = 9 := by decide +kernel

private def route9 : Spiral :=
  ⟨10091, ⟨2, 6, -5, 9⟩, [
    ⟨6, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLL" ++
        "RRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLL" ++
        "LLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR")⟩,
    ⟨2, 0, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLR" ++
        "LRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLL" ++
        "LRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLRLRRRRLRRRRLL" ++
        "LLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLRRRRLRLRRLRRRRLLLLR" ++
        "LRRRRLRRRRLLLLRLRRRRLRLLRRLRLLRRRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR")⟩,
    ⟨1, 0, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLRRLLLLRRLRR" ++
        "RRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRRLLRRRRLLRR" ++
        "LRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨8, 2, Spiral.letters
      ("RRRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLL" ++
        "RRLRLLRLRRRRLRRLLLLRRLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLL" ++
        "LLRLRRRRLRLLRRLLLLRRLLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩,
    ⟨6, 2, Spiral.letters
      ("RRRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRRRRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRLLLLRRR" ++
        "RLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRLRRLRRRRLLLLRLR" ++
        "RRRLRRRRLLLLRLRLLLLRRRRLRRLRRRRLRLRRRRLRLLLLRLRRLLRRRRLLRRLRLLRLRRRRLRRLLLLR" ++
        "RLLLLRRLRRRRLRLRLRRRRLRLLLLRRRRLRRLRRRRLLLLRLRRRRLRRRRLLLLRLRRRRLRLLRRLLLLRR" ++
        "LLRRRRLLRRLRLLRRLLLLRRLLRLRLRRRRLLLLRLR")⟩]⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
-- Kernel reduction checks the finite walk and every track of the first double lap.
private theorem check9 : route9.check squares9 = true := by decide +kernel

/-- The ant on the 9-square board of Bartosz Naskręcki has no eventual turn period.
The finite certificate is checked with `decide +kernel`. A Lean 4.37.1 build of this file
took 37.62 seconds on one processor core, including that computation. -/
theorem nine_not_eventuallyPeriodic : ¬ EventuallyPeriodic (start nine) := by
  exact Spiral.not_eventuallyPeriodic_toFinset route9 squares9 check9

end LangtonAnt.Examples
