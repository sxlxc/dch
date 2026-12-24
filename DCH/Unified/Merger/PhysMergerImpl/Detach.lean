module

public import DCH.Unified.Merger.PhysMergerImpl.Controls
public import DCH.Unified.Merger.PhysMergerImpl.Remap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)


def disconnect (i : ℕ) (d : Bool) (j : Links) : Links :=
  match j i d with
  | none => j
  | some t => setBypass j t (!d) none

def detached (i : ℕ) (j : Links) := disconnect i true (disconnect i false j)

/-- The victim is still live while its two targets are being unhooked. -/
def unhook (d : Bool) : Step 16 10 :=
  .seqList [.clear 8,.read 0 (bypassField d) 2,
    .ifEq 2 8 .skip (.write 2 (bypassField (!d)) 8)]

variable {s : Mem} {h f : Rows 10} {a : ℕ → ℕ} {A : SymSearchChain} {j : Links} {i : ℕ}

theorem unhook_runs (d : Bool) (hc : PtrChainStored h a A j) (hi : i < A.length)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) (ptr : s.reg 0 = .ptr (a i)) :
    ∃ t g, ((unhook d).toRoutine 8).Runs s t 6 s.size ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ g.keys = h.keys ∧
      PtrChainStored g a A (disconnect i d j) := by
  have read (k) (hk : k < A.length) : s.heap.lookup (a k) = some (ptrRow a A j k) := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (hc.nodeRow k hk)),hc.nodeRow k hk]
  have fld : ptrRow a A j i (bypassField d) = linkWord a (j i d) := by cases d <;> rfl
  unfold disconnect
  cases e : j i d with
  | none =>
    let t := (s.put 8 .nil).put 2 .nil
    have ev : (unhook d).exec s = some t := by
      simp +decide [unhook,Step.seqList,Step.exec,Store.put,ptr,read i hi,fld,e,linkWord,t]
    refine ⟨t,h,(Step.sound _ 8 ev).1,?_,?_,?_,heap,sep,rfl,hc⟩
    all_goals simp +decide [t,Store.put]
  | some k =>
    have hk := (hc.directed i hi d k e).1
    let row := Function.update (ptrRow a A j k) (bypassField (!d)) Word.nil
    let t : Mem := ⟨((s.put 8 .nil).put 2 (.ptr (a k))).reg,s.heap.insert (a k) row⟩
    have ev : (unhook d).exec s = some t := by
      simp +decide [unhook,Step.seqList,Step.exec,Store.put,ptr,read i hi,read k hk,fld,e,linkWord,t,row]
    obtain ⟨new,keys,_⟩ := ptrChain_set_bypass hc hk (!d) none (by simp)
    refine ⟨t,h.insert (a k) row,(Step.sound _ 8 ev).1,?_,?_,?_,?_,
      rows_disjoint_insert_left sep (sep _ (Finmap.mem_of_lookup_eq_some (hc.nodeRow k hk))),keys,new⟩
    · simp +decide [t,Store.put]
    · simp +decide [t,Store.put]
    · simp +decide [t,Store.put]
    change s.heap.insert _ _ = _
    rw [heap,Finmap.insert_union]

end Link

end DCH.Unified.Merger.PhysMergerImpl
