module
public import DCH.Unified.Merger.ColumnRay.PaddedParts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {s : StoreCol} {o f : Rows} {phi : ℕ} {l r : List Loc} {wall : Bool}
  {q : Query} {xs ys : List Item}

def saveCore : Step R_tp 10 := .seqList [
  .copy (port 0) (high 0),.copy (port 24) (high 24),.copy (port 25) (high 25),.clear (high 26)]

def KeptSlots (s t : StoreCol) :=
  ∀ i : Fin 32, 6 ≤ i.val → i.val < 24 → bankRegs t i = bankRegs s i

theorem KeptSlots.args {t} (k : KeptSlots s t) (h : q.loaded s) : q.loaded t := by
  unfold Query.loaded;unfold KeptSlots at k;simp (disch := decide) only [k];exact h

theorem saveCore_runs (hp : s.heap = o ∪ f) (ds : o.Disjoint f)
    (tree : ColumnTree ((low s).reg 0) ((low s).reg 24) ((low s).reg 25) (l++r) phi o) :
    ∃ t xs ys, (saveCore.toRoutine (port 27)).Runs s t 7 s.size ∧ t.heap = s.heap ∧
      KeptSlots s t ∧ Core t xs ys phi o f ∧ entries xs = columns l ∧ entries ys = columns r := by
  obtain ⟨items,model,eq,first,last⟩ := tree.unpack
  rw [columns,List.map_append] at eq
  obtain ⟨xs,ys,rfl,ex,ey⟩ := List.map_eq_append_iff.mp eq
  let t := (((s.put (high 0) (s.reg (port 0))).put (high 24) (s.reg (port 24))).put
    (high 25) (s.reg (port 25))).put (high 26) .nil
  have ex' : saveCore.exec s = some t := by
    simp [saveCore,Step.exec,Step.seqList,t,Store.put,high,Fusion.separate]
  refine ⟨t,xs,ys,(Step.sound _ _ ex').1,rfl,?_,⟨?_,?_,?_,?_,hp,ds⟩,ex,ey⟩
  · intro i lo hi
    change t.reg (high i) = s.reg (high i)
    simp (disch := apply high_ne;omega) [t,Store.put]
  all_goals simp (disch := apply Fusion.slots_ne;decide) only
    [bankRegs,Fusion.reg_saved,t,Store.put,high,Function.update_self,Function.update_of_ne]
  · exact model
  · exact first
  exact last

theorem storeHalves {a b : Rows} {p z : ℕ} (h : Halves (low s).reg l r a b p z) :
    ∃ t, (stash.toRoutine (port 27)).Runs s t 11 s.size ∧ t.heap = s.heap ∧
      Halves (bankRegs t) l r a b p z ∧ KeptSlots s t ∧ bankRegs t 26 = bankRegs s 26 := by
  let u := ((s.put (high 0) (s.reg (port 0))).put (high 2) (s.reg (port 2))).put (high 28) (s.reg (port 28))
  let t := ((u.put (high 29) (s.reg (port 29))).put (high 30) (s.reg (port 30))).put (high 31) (s.reg (port 31))
  have ex : stash.exec s = some t := by
    simp [stash,Step.seqList,Step.exec,Store.put,t,u,high,Fusion.separate]
  have keep (i : Fin 32) (lo : 6 ≤ i.val) (hi : i.val < 28) : bankRegs t i = bankRegs s i := by
    change t.reg (high i) = s.reg (high i)
    simp (disch := apply high_ne;omega) [t,u,Store.put]
  refine ⟨t,(Step.sound _ _ ex).1,rfl,⟨?_,?_⟩,fun i a b => keep i a (by omega),
    keep 26 (by decide) (by decide)⟩
  all_goals simp (disch := apply Fusion.slots_ne;decide) only
    [bankRegs,Fusion.reg_saved,t,u,high,Store.put,Function.update_self,Function.update_of_ne]
  · exact h.left
  exact h.right

end DCH.Unified.Merger.ColumnRay.Exact
