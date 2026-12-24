module
public import DCH.Unified.Merger.ColumnRay.Split
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionLoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open Fusion (slots_ne reg_saved separate)
def stash : Step R_tp 10 := .seqList [
  .copy (port 0) (high 0),.copy (port 2) (high 2),.copy (port 28) (high 28),
  .copy (port 29) (high 29),.copy (port 30) (high 30),.copy (port 31) (high 31)]
def C_col_split := cutFee + 12
def splitRoutine : Program := .seq (port 27) (embed splitCode) (stash.toRoutine (port 27))

variable {s : StoreCol} {v : Window} {l r o f : Rows} {q z phi : ℕ}

theorem stash_runs (pair : Pair (low s).reg v l r q z) :
    ∃ t, (stash.toRoutine (port 27)).Runs s t 11 s.size ∧ t.heap = s.heap ∧
      Pair (bankRegs t) v l r q z ∧ bankRegs t 10 = bankRegs s 10 ∧ bankRegs t 11 = bankRegs s 11 := by
  let a := ((s.put (high 0) (s.reg (port 0))).put (high 2) (s.reg (port 2))).put (high 28) (s.reg (port 28))
  let t := ((a.put (high 29) (s.reg (port 29))).put (high 30) (s.reg (port 30))).put (high 31) (s.reg (port 31))
  have ex : stash.exec s = some t := by
    simp [stash,Step.seqList,Step.exec,Store.put,t,a,high,Fusion.separate]
  refine ⟨_,(Step.sound _ _ ex).1,rfl,⟨?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp (disch := exact slots_ne (by decide)) only
    [bankRegs,reg_saved,t,a,high,Store.put,Function.update_self,Function.update_of_ne]
  · exact pair.left
  · exact pair.right
  · exact pair.leftItem
  exact pair.rightItem

theorem splitRoutine_runs {τ : PerturbCmp.Params} {w : Loc}
    (input : Input (low s) v w phi o f) (h : Brackets τ v w) :
    ∃ t l r q z k, splitRoutine.Runs s t k (splitPeak v f) ∧
      t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧ Pair (bankRegs t) v l r q z ∧
      bankRegs t 10 = bankRegs s 10 ∧ bankRegs t 11 = bankRegs s 11 ∧
      k + reserve v.left.length q + reserve v.right.length z ≤
        reserve v.all.length phi + C_col_split := by
  obtain ⟨u,l,r,q,z,k,go,hu,dl,df,p,bill⟩ := splitCode_runs input h
  obtain ⟨y,call,out,keep⟩ := embed_runs (s:=s) go
  obtain ⟨t,run,ht,pair,a,b⟩ := stash_runs (s:=y) (v:=v) (l:=l) (r:=r) (q:=q) (z:=z)
    (by rw [out];exact p)
  refine ⟨_,_,_,_,_,_,(Routine.seq_runs (port 27) call run).mono le_rfl
    (max_le le_rfl call.output_size),ht.trans ((congrArg Store.heap out).trans hu),dl,df,pair,
    a.trans (congrFun keep _),b.trans (congrFun keep _),by unfold C_col_split;omega⟩

end DCH.Unified.Merger.ColumnRay
