module
public import DCH.Unified.Merger.ColumnRay.SimSteps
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

theorem guard_eq {w : Word} (g : image x s reg4 = w) (n : image x s rNull = .nil) :
    s.reg (cell reg4) = s.reg (cell rNull) ↔ w = .nil := by
  rw [←g,←n,image_get (by decide : reg4 ≠ rKey),image_get (by decide : rNull ≠ rKey)]

theorem singleRun (c : Context wall o f x q s) (ctx : SearchCtx tree o x)
    (inv : SingleInv tree x h i (image x s))
    (z : h = 0 → image x s reg4 = .nil) (nz : 0 < h → image x s reg4 ≠ .nil) :
    ∃ t j, (loop singleSim wall).Runs s t (h*(price singleSim wall+2)+1) s.size ∧
      Same s t ∧ SingleInv tree x 0 j (image x t) := by
  induction h generalizing s i with
  | zero =>
    exact ⟨_,_,(whileNeq_done ((guard_eq (z rfl) inv.hnull).mpr rfl)).mono
      (by simp) le_rfl,⟨rfl,rfl⟩,inv⟩
  | succ k ih =>
    have ne := mt (guard_eq (w:=image x s reg4) rfl inv.hnull).mp (nz (by omega))
    obtain ⟨j,r,ex,next,hz,hn⟩ := searchSingleStep_exec (frame:=∅) ctx inv
    obtain ⟨u,go,keep,rfl⟩ := simulate singleSim c ex
    obtain ⟨t,l,run,out,a⟩ := ih (c.move keep) next hz hn
    exact ⟨_,_,(whileNeq_step ne go run).mono (by rw [Nat.succ_mul];omega)
      (by rw [keep.size];omega),keep.trans out,a⟩

def AfterPair (tree : NTree H) (x : ℝ) (h : ℕ) (s : StoreCol) :=
  (∃ j, PairInv tree x 0 j (image x s)) ∨
    ∃ k j, k ≤ h ∧ SingleInv tree x k j (image x s) ∧ image x s reg4 = .nil

theorem pairRun (c : Context wall o f x q s) (ctx : SearchCtx tree o x)
    (inv : PairInv tree x h i (image x s)) :
    ∃ t, (loop pairSim wall).Runs s t (h*(price pairSim wall+2)+1) s.size ∧
      Same s t ∧ AfterPair tree x h t := by
  induction h generalizing s i with
  | zero =>
    exact ⟨_,(whileNeq_done ((guard_eq (inv.hguard0 rfl) inv.hnull).mpr rfl)).mono
      (by simp) le_rfl,⟨rfl,rfl⟩,.inl ⟨_,inv⟩⟩
  | succ k ih =>
    have ne := mt (guard_eq (w:=image x s reg4) rfl inv.hnull).mp (inv.hguardS (by omega))
    obtain ⟨r,ex,next⟩ := searchPairStep_exec (frame:=∅) ctx inv
    obtain ⟨u,go,keep,rfl⟩ := simulate pairSim c ex
    rcases next with ⟨j,a⟩|⟨j,a,g⟩
    · obtain ⟨t,run,out,post⟩ := ih (c.move keep) a
      refine ⟨_,(whileNeq_step ne go run).mono (by rw [Nat.succ_mul];omega)
        (by rw [keep.size];omega),keep.trans out,?_⟩
      rcases post with p|⟨l,m,le,r⟩
      · exact .inl p
      exact .inr ⟨l,m,by omega,r⟩
    have stop := (guard_eq g a.hnull).mpr rfl
    exact ⟨_,(whileNeq_step ne go (whileNeq_done stop)).mono (by rw [Nat.succ_mul];omega)
      (by rw [keep.size];omega),keep,.inr ⟨k,j,by omega,a,g⟩⟩

end DCH.Unified.Merger.ColumnRay.Exact
