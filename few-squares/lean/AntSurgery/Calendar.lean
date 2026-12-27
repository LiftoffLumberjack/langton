module

public import AntSurgery.Rays
public import AntSurgery.Ending

/-!
This file is by the Codex agent.

# The 22 possible first reads of an entire late lap

Only the 220 positions of one piece of the reference trail are needed.
The theorem `reference_again` reduces *any* old visit to a local collision.
Translation then makes that test periodic. A new square in phase i can
be located m laps further on. Its address and its time are both exact.
-/

@[expose] public section
namespace AntSurgery.FirstRows

open Walk Trail

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 19000

def tick (j : Nat) := 9977+j
def here (j : Nat) := (run (tick j) (start [])).pos
def unused (j : Nat) := First (start []) (here j) (tick j)

/-- It is essential that the interval of old contacts be checked against
the whole prefix, not merely one period. The last 116 departures suffice. -/
theorem local_test (j : Nat) (late : 728 ≤ j) :
    unused j ↔ ∀ d, d < 116 → here (j-(d+1)) ≠ here j := by
   constructor
   · intro f d small
     exact f.2 (tick (j-(d+1))) (by unfold tick;omega)
   · refine fun clear=>⟨rfl,?_⟩
     intro n before eq
     obtain ⟨k,old,near,same⟩:=reference_again n j late before eq
     unfold tick at before
     let d:=9977+j-k-1
     apply clear d (by unfold d;omega)
     unfold here tick
     rw [show 9977+(j-(d+1))=k by unfold d;omega]
     exact same

theorem displaced (i : Nat) : here (i+104) = plus (here i) (-2,-2) := by
  unfold here tick
  rw [← Nat.add_assoc, Nat.add_right_comm 9977 i 104]
  exact (reference_moves i).1

theorem lap (j : Nat) (late : 728 ≤ j) : unused (j+104) ↔ unused j := by
   rw [local_test _ (by omega),local_test _ late]
   apply forall_congr'
   intro i
   apply imp_congr_right
   intro hi
   rw [show j+104-(i+1)=j-(i+1)+104 by omega,displaced,displaced]
   unfold plus
   simp only [ne_eq,Prod.ext_iff]
   omega

/-- 758 + 15 · 104 = 2,318. -/
def phases : List Nat :=
  [2,8,15,16,17,25,26,27,30,31,32,40,41,42,45,59,87,88,89,101,102,103]

def clock (i m : Nat) := 12295+i+m*104
def source (i : Nat) := (run (12295+i) (start [])).pos

def outside (j : Nat) : Nat → Bool
  | 0 => true
  | d+1 => cond ((trail 3 (j-(d+1))).1 == (trail 3 j).1) false (outside j d)

def phasesOK : Nat → Bool
  | 0 => true
  | i+1 => cond (outside (758+i) 116 == decide (i∈phases)) (phasesOK i) false

theorem computed : phasesOK 104 = true ∧ phases.length = 22 ∧ phases.Nodup := by
   decide +kernel

theorem trace_start (n : Nat) :
    (run (9977 + n) (start [])).pos.1 = (run 9977 (start [])).pos.1 + (trail 3 n).1.1 ∧
      (run (9977 + n) (start [])).pos.2 = (run 9977 (start [])).pos.2 + (trail 3 n).1.2 := by
  have head : (trail 3 0).2 = (run 9977 (start [])).dir := by rw [empty_begin.1]; rfl
  have way := follow (start []) 9977 0 n 3 head
    (fun i _ => by rw [Nat.zero_add]; exact empty_colours i) n (Nat.le_refl n)
  have zero : (trail 3 0).1 = (0, 0) := rfl
  rw [Nat.zero_add, zero] at way
  simp only [Int.sub_zero] at way
  exact ⟨way.1, way.2.1⟩


theorem apart (j k : Nat) : here j ≠ here k ↔ (trail 3 j).1 ≠ (trail 3 k).1 := by
  have a:=trace_start j
  have b:=trace_start k
  unfold here tick
  simp only [ne_eq,Prod.ext_iff]
  omega

theorem outside_ok (j d : Nat) :
    outside j d = true ↔ ∀ k, k < d → here (j-(k+1)) ≠ here j := by
  induction d with
  | zero => simp [outside]
  | succ d ih =>
    rw [outside]
    cases eq : ((trail 3 (j-(d+1))).1 == (trail 3 j).1) with
    | true =>
      simp only [Bool.cond_true,Bool.false_eq_true,false_iff]
      intro h
      exact (apart _ _).mp (h d (by omega)) (eq_of_beq eq)
    | false =>
      rw [Bool.cond_false,ih]
      refine ⟨?_,fun h k hk=>h k (by omega)⟩
      intro h k hk
      by_cases last : k=d
      · rw [last]
        exact (apart _ _).mpr (fun e => by rw [e] at eq; simp at eq)
      exact h k (by omega)

theorem checked (n : Nat) (ok : phasesOK n = true) (i : Nat) (hi : i<n) :
    outside (758+i) 116 = decide (i∈phases) := by
  induction n with
  | zero => omega
  | succ n ih =>
     rw [phasesOK] at ok
     cases e : (outside (758+n) 116 == decide (n∈phases)) with
     | false => rw [e] at ok;cases ok
     | true =>
       by_cases h : i=n
       · rw [h];exact eq_of_beq e
       rw [e] at ok
       exact ih ok (by omega)

theorem real (b m : Nat) (lo : 728 ≤ b) : unused (b+m*104) ↔ unused b := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,←Nat.add_assoc,lap _ (by omega),ih]

/-- Exactly the same 22 phases in every later lap. -/
theorem classify (i m : Nat) (hi : i<104) :
    First (start []) (run (clock i m) (start [])).pos (clock i m) ↔ i∈phases := by
  have when : clock i m = tick (758+i+(15+m)*104) := by unfold clock tick;omega
  rw [when]
  change unused _ ↔ _
  rw [real _ _ (by omega),local_test _ (by omega),←outside_ok,checked _ computed.1 _ hi,
      decide_eq_true_eq]

theorem address (i m : Nat) :
    (run (clock i m) (start [])).pos = target (source i) (-2,-2) m := by
   induction m with
   | zero => simp [clock,target,source,plus]
   | succ m ih =>
     have go:=displaced (clock i m-9977)
     unfold here tick at go
     rw [show 9977+(clock i m-9977)=clock i m by unfold clock;omega,
       show 9977+(clock i m-9977+104)=clock i (m+1) by unfold clock;omega] at go
     rw [go,ih]
     unfold target plus
     simp only [Int.natCast_succ,Int.mul_add,Int.mul_one]
     exact Prod.ext (by simp only;omega) (by simp only;omega)

/-- This is exactly the entry in the contact tree, on the whole plane. -/
theorem enter (i m : Nat) (hi : i<104) (selected : i∈phases) :
    New [] (target (source i) (-2,-2) m) := by
   rw [← address]
   exact ⟨by simp,clock i m,(classify i m hi).mpr selected,by simp⟩

#print axioms classify
#print axioms address
#print axioms enter

end AntSurgery.FirstRows
end
