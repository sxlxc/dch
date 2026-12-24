module
public import DCH.Unified.Merger.ColumnRay.SimLoops
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {H : ℕ} {tree : NTree H} {wall : Bool} {o f : Rows} {x : ℝ} {q : Query}
  {s : StoreCol} {h i : ℕ}

def down (w : Bool) : Program := .seq (port 27) (machine enterSim w)
  (.seq (port 27) (loop pairSim w) (.seq (port 27) (machine pairEndSim w)
    (.seq (port 27) (loop singleSim w) (machine endSim w))))
def downFee (w : Bool) := price enterSim w + price pairSim w + price pairEndSim w +
  price singleSim w + price endSim w + 12

theorem down_runs (c : Context wall o f x q s) (ctx : SearchCtx tree o x)
    (inv : BracketInv tree x h i (image x s)) :
    ∃ t, (down wall).Runs s t (downFee wall*(1+h)) s.size ∧
      Same s t ∧ t.reg (cell rItem) = predWord tree.inOrder x := by
  obtain ⟨_,ex,enter⟩ := searchEnterStep_exec (frame:=∅) ctx inv
  obtain ⟨u,one,a,rfl⟩ := simulate enterSim c ex
  have mid : ∃ v k, (loop pairSim wall).Runs u v (h*(price pairSim wall+2)+1) u.size ∧
      Same u v ∧ k ≤ h ∧ (DoneInv tree x (image x v) ∨
        (∃ j, PairInv tree x 0 j (image x v)) ∨ ∃ j, SingleInv tree x k j (image x v)) := by
    rcases enter with d|⟨j,p⟩|⟨z,g⟩
    · exact ⟨_,0,(whileNeq_done ((guard_eq d.hreg4 d.hnull).mpr rfl)).mono
        (by omega) le_rfl,⟨rfl,rfl⟩,by omega,.inl d⟩
    · obtain ⟨v,go,b,p⟩ := pairRun (c.move a) ctx p
      rcases p with hit|⟨k,j,hk,z,_⟩
      · exact ⟨_,0,go,b,by omega,.inr (.inl hit)⟩
      exact ⟨_,k,go,b,hk,.inr (.inr ⟨j,z⟩)⟩
    exact ⟨_,h,(whileNeq_done ((guard_eq g z.hnull).mpr rfl)).mono
      (by omega) le_rfl,⟨rfl,rfl⟩,le_rfl,.inr (.inr ⟨i,z⟩)⟩
  obtain ⟨v,k,two,b,le,post⟩ := mid
  have cv := (c.move a).move b
  obtain ⟨_,ex,after⟩ := searchPairFinishStep_exec (frame:=∅) ctx post
  obtain ⟨y,three,d,rfl⟩ := simulate pairEndSim cv ex
  have last : ∃ z, (loop singleSim wall).Runs y z (k*(price singleSim wall+2)+1) y.size ∧
      Same y z ∧ (DoneInv tree x (image x z) ∨ ∃ j, SingleInv tree x 0 j (image x z)) := by
    rcases after with done|⟨j,p,g,n⟩
    · exact ⟨_,(whileNeq_done ((guard_eq done.hreg4 done.hnull).mpr rfl)).mono
        (by omega) le_rfl,⟨rfl,rfl⟩,.inl done⟩
    obtain ⟨z,j,run,e,out⟩ := singleRun (cv.move d) ctx p g n
    exact ⟨_,run,e,.inr ⟨_,out⟩⟩
  obtain ⟨z,four,e,last⟩ := last
  obtain ⟨_,ex,res⟩ := searchSingleFinishStep_exec (frame:=∅) ctx last
  obtain ⟨t,five,f,rfl⟩ := simulate endSim ((cv.move d).move e) ex
  have run := Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two
    (Routine.seq_runs (port 27) three (Routine.seq_runs (port 27) four five)))
  refine ⟨_,run.mono ?_ (by simp [e.size,d.size,b.size,a.size]),
    (((a.trans b).trans d).trans e).trans f,by rw [image_get (by decide : rItem ≠ rKey)] at res;exact res⟩
  have lim := Nat.mul_le_mul_right (price singleSim wall+2) le
  rw [Nat.mul_add (downFee wall),Nat.mul_one,Nat.mul_comm (downFee wall) h,downFee]
  simp only [Nat.mul_add] at lim ⊢
  omega

end DCH.Unified.Merger.ColumnRay.Exact
