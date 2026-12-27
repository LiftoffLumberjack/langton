module

public import AntSurgery.Reduction

/-!
This file is by the Codex agent.

# An exact list of the possible next contacts

The ant has paid for all old squares before the row begins. Its drift
increases twice the axial coordinate by eight each lap. For each phase it
is enough to exclude contact with the finite old prefix for the NEXT lap.
Then every address of a fresh phase is legal, with no exceptions in the
middle. The clock and price in this statement concern the parent walk.
-/

@[expose] public section
namespace AntSurgery.Finish
open Walk Trail

set_option autoImplicit false
set_option maxHeartbeats 0

variable (F : Finish) (S : Board)

/-- This condition is a single strict height inequality for each old pose
and each original black square. -/
def Front (i : Nat) : Prop :=
  (∀ j, j < F.time + 104 →
     level F.heading (run j (start S)).pos < level F.heading (F.atStep S i) + 8) ∧
  ∀ z ∈ S, level F.heading z < level F.heading (F.atStep S i) + 8

theorem rises (valid : F.Valid S) (i : Nat) :
    level F.heading (F.atStep S (i+104)) = level F.heading (F.atStep S i) + 8 := by
  rw [F.lap S valid,level_plus,level_drift]

/-- Every translate after the first one is a first visit if the original
was, and the next image already lies above the old prefix. -/
theorem first_lap (valid : F.Valid S) (i : Nat) (front : F.Front S i)
    (first : First (start S) (F.atStep S i) (F.time+i)) (m : Nat) :
    First (start S) (F.atStep S (i+m*104)) (F.time+(i+m*104)) ∧
    level F.heading (F.atStep S i) ≤ level F.heading (F.atStep S (i+m*104)) := by
  induction m with
  | zero => simp only [Nat.zero_mul,Nat.add_zero]; exact ⟨first,Int.le_refl _⟩
  | succ m ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    have height:=F.rises S valid (i+m*104)
    have order:=ih.2
    refine ⟨⟨rfl,?_⟩,by omega⟩
    intro j early same
    by_cases small : j < F.time+104
    · have h:=front.1 j small
      rw [same] at h
      omega
    obtain ⟨l,rfl⟩ : ∃ l, j=F.time+(l+104) := ⟨j-(F.time+104),by omega⟩
    change F.atStep S (l+104)=F.atStep S _ at same
    rw [F.lap S valid,F.lap S valid] at same
    have old := ih.1.2 (F.time+l) (by omega)
    apply old
    change F.atStep S l = F.atStep S (i+m*104)
    have X:=congrArg Prod.fst same
    have Y:=congrArg Prod.snd same
    unfold plus at X Y
    simp only at X Y
    exact Prod.ext (by omega) (by omega)

/-- The extra square may be moved by *any* number of periods. In particular
this conclusion has no cutoff in the coordinates. -/
theorem first_ray (valid : F.Valid S) (i : Nat) (front : F.Front S i)
    (first : First (start S) (F.atStep S i) (F.time+i))
    (fresh : F.atStep S i ∉ S)
    (paid : ∀ z ∈ S, ∃ n, n < F.time+i ∧ First (start S) z n) (m : Nat) :
    New S (target (F.atStep S i) (drift F.heading) m) := by
  have move : target (F.atStep S i) (drift F.heading) m = F.atStep S (i+m*104) :=
    (F.ray S valid i m).symm
  rw [move]
  refine ⟨?_,F.time+(i+m*104),(F.first_lap S valid i front first m).1,?_⟩
  · cases m with
    | zero => simpa using fresh
    | succ n =>
      intro mem
      rw [Nat.succ_mul,←Nat.add_assoc] at mem
      have hb:=front.2 _ mem
      have hc:=F.rises S valid (i+n*104)
      have := (F.first_lap S valid i front first n).2
      omega
  · intro z hz
    obtain ⟨u,hu,f⟩:=paid z hz
    exact ⟨u,by omega,f⟩

/-- A phase already visited during the translated part of the walk can
never be made fresh merely by waiting for another period. -/
theorem reuse (valid : F.Valid S) (r i m : Nat) (foot : ¬F.Fresh S r i) :
    ¬ First (start S) (F.atStep S (r+i+m*104)) (F.time+(r+i+m*104)) := by
  intro visit
  apply foot
  intro j hj same
  have early : F.time+(j+m*104)<F.time+(r+i+m*104) := by omega
  apply visit.2 _ early
  change F.atStep S (j+m*104)=_
  rw [F.ray S valid,F.ray S valid,same]

#print axioms first_ray
#print axioms reuse
end AntSurgery.Finish
end
