module
import AntSurgery
open AntSurgery
#print axioms Node.at_strips
#print axioms Node.Settled.highway
#print axioms Node.Settled.next
#print axioms tree_highway_of
#print axioms Node.all_kinds
#print axioms NodeExample.settled
#print axioms NodeExample.family
#synth ∀ (N : Node) (how : How), Decidable (N.Settled how)
#check @tree_highway_of
#print Tree
