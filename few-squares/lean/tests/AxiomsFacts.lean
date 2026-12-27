module
import AntSurgery
open AntSurgery
#print axioms Facts.reasons
#print axioms Facts.highway
#print axioms Facts.margins
#print axioms Facts.children
#print axioms Example.facts
#print axioms Example.family
#print axioms Example.no_facts
#print axioms NodeFacts.ready
#print axioms NodeFacts.highway
#print axioms NodeFacts.decides
#print axioms NodeFacts.children
#print axioms ListExample.facts
#print axioms ListExample.not_clean
#print axioms ListExample.family
#print axioms ListExample.last
#print axioms ListExample.decides
#synth ∀ S halts seen cs gs, Decidable (Facts S halts seen cs gs)
#synth ∀ S h N gs, Decidable (MarginFacts S h N gs)
#synth ∀ S h gs, Decidable (NodeFacts S h gs)
#synth ∀ S N gs, Decidable (LastFacts S N gs)
