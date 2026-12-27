module

public import AntSurgery.Records
import AntSurgery.Period

/-!
# Lemma 3.1, the launch and the last infinite suffix
Proof contribution by Codex. Both operations preserve the entire word
of colours read after two possibly different clocks. The reference period is
used only to reset the origin of the comparison at the end.
-/

public section
namespace AntSurgery.CutProof
open AntSurgery.Walk
set_option autoImplicit false
set_option maxHeartbeats 0

def offset (j : Int) : Square := (2*j,2*j)

theorem equal_launch {a b : World} (pose : a.toPose=b.toPose)
    (paint : ∀ z,a.black z=b.black z) : a=b := by
  cases a;cases b
  simp only [World.toPose,Pose.mk.injEq] at pose
  simp only [World.mk.injEq];exact ⟨pose.1,pose.2,funext paint⟩

theorem one_copy (S : List Square) (w : Int) (k : Nat) :
    copies S w k 1=S := by
   have h : shift w 0=id := by
      funext p
      simp [shift,plus]
   simp [copies,h]

theorem address (S : List Square) (w j : Int) (p : Square) :
    p ∈ S.map (shift w j) ↔
    (p∈S ∧ val p<w) ∨ (plus (opp (offset j)) p ∈ S ∧ w≤val (plus (opp (offset j)) p)) := by
   rw [List.mem_map]
   constructor
   · rintro ⟨q,h,rfl⟩
     by_cases hi : w≤val q
     · right
       rw [shift,ite_eq_left hi]
       have eq : plus (opp (offset j)) (plus q (2*j,2*j))=q := by
           apply Prod.ext <;> simp only [offset,opp,plus] <;> omega
       rw [eq];exact ⟨h,hi⟩
     · left
       rw [shift,ite_eq_right hi]
       exact ⟨h,by omega⟩
   · rintro (⟨h,lo⟩|⟨h,hi⟩)
     · exact ⟨p,h,by rw [shift,ite_eq_right (by omega)]⟩
     · refine ⟨_,h,?_⟩
       rw [shift,ite_eq_left hi]
       apply Prod.ext <;> simp only [plus,opp,offset] <;> omega

theorem pull_start (S : List Square) (w : Int) (k : Nat)
    (below : 0<w) (free : Empty S w k) :
    Pull (cut w) (gap k) (start S) = start (copies S w k 0) := by
   have localStart : cut w (start S).pos=true := by simpa [start,cut,val] using below
   apply equal_launch
   · simp [Pull,paste,start,cut,val,below,World.toPose]
   · intro p
     change (if cut w p then decide (p∈S) else
             decide (plus (opp (opp (gap k))) p ∈ S)) = decide (p ∈ copies S w k 0)
     rw [opposite]
     have form : opp (offset ((((0:Nat):Int)-1)*k)) = gap k := by
         apply Prod.ext <;> simp [opp,offset,gap] <;>omega
     have f : val (plus (gap k) p)=val p+4*k := by simp only [val,plus,gap];omega
     by_cases a : val p<w
     · rw [show cut w p=true from decide_eq_true a,ite_eq_left rfl]
       apply decide_eq_decide.mpr
       rw [copies,address,form]
       constructor
       · exact fun present=>Or.inl ⟨present,a⟩
       · rintro (⟨hp,_⟩|⟨hp,high⟩)
         · exact hp
         · exact False.elim (free _ hp ⟨high,by omega⟩)
     · rw [show cut w p=false from decide_eq_false a,ite_eq_right (by decide : ¬ false=true)]
       apply decide_eq_decide.mpr
       rw [copies,address,form]
       simp [a,show w≤val (plus (gap k) p) by omega]

/-- At each expansion the original launch supplies the whole lower copy.
The upper launch is read at the inverse translation. -/
theorem expand_start (S : List Square) (w : Int) (k : Nat) (m : Nat)
    (below : 0<w) (free : Empty S w k) :
    Expand (cut w) (gap k) (start S) m = start (copies S w k (m+1)) := by
   induction m with
   | zero => rw [Expand,one_copy]
   | succ m ih =>
      rw [Expand,ih,other]
      let q:=w+4*k
      have low : 0<q := by unfold q;omega
      apply equal_launch
      · simp [paste,start,cut,val,World.toPose,show 0<w+(4*(k:Int)) by omega]
      · intro p
        let back : Int := (m:Int)*k
        have nonneg : 0≤back := Int.mul_nonneg (by omega) (by omega)
        let z:=plus (opp (gap k)) p
        let far:=plus (opp (offset back)) z
        have eq : plus (opp (offset ((((m+1+1:Nat):Int)-1)*k))) p=far := by
           have d : (((m+1+1:Nat):Int)-1)*k=back+k := by
              rw [show ((m+1+1:Nat):Int)-1=(m:Int)+1 by omega,Int.add_mul,Int.one_mul]
           rw [d]
           apply Prod.ext <;> simp only [opp,offset,plus,gap,z,far] <;>omega
        have idx : (((m+1:Nat):Int)-1)*k=back := by simp [back]
        have e1 : val z=val p-4*k := by simp only [z,plus,opp,val,gap];omega
        have e2 : val far=val z-4*back := by simp only [far,plus,opp,val,offset];omega
        change (if cut q p then decide (p∈S) else decide (z ∈ copies S w k (m+1))) =
                decide (p∈copies S w k (m+1+1))
        by_cases short : val p<q
        · rw [show cut q p=true from decide_eq_true short,ite_eq_left rfl]
          apply decide_eq_decide.mpr
          rw [copies,address,eq]
          unfold q at short
          constructor
          · intro h
            have hz:=free _ h
            exact Or.inl ⟨h,by omega⟩
          · rintro (⟨h,_⟩|⟨_,h⟩)
            · exact h
            · omega
        · rw [show cut q p=false from decide_eq_false short,ite_eq_right (by decide : ¬ false=true)]
          apply decide_eq_decide.mpr
          unfold q at short
          simp only [copies,address,idx,eq]
          change ((z∈S ∧ val z<w) ∨ (far∈S ∧ w≤val far)) ↔ _
          simp [show ¬val p<w by omega,show ¬val z<w by omega]

theorem strip_of_period (periodic : Repeats) (S : List Square) (w : Int) (k : Nat) (below : 0 < w) (free : Empty S w k)
    (same : SameList (start S) w (w + 4 * k)) (m : Nat) :
    Highway (start (copies S w k m)) ↔ Highway (start S) := by
   obtain ⟨n,hs⟩:=same
   have fix : Fixed (cut w) (gap k) (start S) n:=translate_word (hs n (Nat.le_refl _)).2.2
   have initial : cut w (start S).pos=true := by simpa [cut,val,start] using below
   have grows : ∀ p, cut w p=true → farCut (cut w) (gap k) p=true := by
       rw [other]
       simp only [cut,decide_eq_true_eq]
       intros;omega
   have endSide := parked fix (fun i a=>(hs i a).1) (fun i a=>(hs i a).2.1) initial grows
   cases m with
   | zero =>
       obtain ⟨_,_,lower,upper⟩:=remove_strip (m:=n) (n:=n) initial grows fix
       rw [←pull_start S w k below free]
       rcases endSide with h|h
       · exact ((lower h).both periodic).symm
       · exact ((upper h).both periodic).symm
   | succ m =>
       obtain ⟨_,_,_,_,lower,upper⟩:=stretch initial grows fix endSide m
       rw [←expand_start S w k m below free]
       rcases endSide with h|h
       · exact ((lower h).both periodic).symm
       · exact ((upper h).both periodic).symm

end AntSurgery.CutProof

namespace AntSurgery

/-- Lemma 3.1 for every launch, strip width and number of copies. -/
theorem strip (S : List Square) (w : Int) (k : Nat) (below : 0 < w) (free : Empty S w k)
    (same : SameList (start S) w (w + 4 * k)) (m : Nat) :
    Highway (start (copies S w k m)) ↔ Highway (start S) :=
   CutProof.strip_of_period reference_period S w k below free same m

end AntSurgery
