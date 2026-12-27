module
import AntSurgery
open AntSurgery
#print axioms Certified.highway
#print axioms Certified.tree
#print axioms Node.has_of_sheet
#print axioms Node.reaches_square
#print axioms Node.reaches_ray
#print axioms Sheet.lies_of_cover
#print axioms SheetExample.covered
#print axioms SheetExample.not_covered
#synth ∀ (n : Nat) (F : Sheet n) (T : List (Node × How)) (ps : List (Patch n)) (B U : Fin n → Nat), Decidable (F.Covered T ps B U)
#check @Certified.highway
#print Certified
