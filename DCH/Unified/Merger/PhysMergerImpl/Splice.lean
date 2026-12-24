module

public import DCH.Unified.Merger.PhysMergerImpl.Close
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

def enter : Step 16 10 := .seqList [.read 0 3 2, .read 0 4 3, .clear 8]

def splice (tag : Tag) : CertRefine.Program :=
  .seq 8 (enter.toRoutine 8) (joinGap tag)

variable {h g f : Rows 10} {s : Mem} {a : ℕ → ℕ} {A : SymSearchChain} {j : Links}
    {i : ℕ} {tag : Tag} {xs : List Point} {bs : List ℕ}

def Spliced (tag : Tag) (h g : Rows 10) (a : ℕ → ℕ) (A : SymSearchChain) (j : Links)
    (i : ℕ) (xs : List Point) (bs : List ℕ) :=
  Joined tag h g (a (i-1)) (a (i+1)) (a i) (ptrRow a A j (i-1)) (ptrRow a A j (i+1)) xs bs

/-- The padded lists have a live neighbor on each side of every real
occurrence. No positions are passed to the program. -/
theorem splice_runs (tag : Tag) (hc : PtrChainStored h a A j)
    (pos : 0 < i) (inside : i+1 < A.length)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) (cur : s.reg 0 = .ptr (a i))
    {d : Directory} {ads : List ℕ}
    (base : ∀ x ∈ xs, ∃ row, f.lookup (d.base x) = some row ∧
      row 0 = .scalar x.1 ∧ row 1 = .scalar x.2)
    (pkt : Packet10 d f (s.reg 1) xs ads) :
    ∃ t g bs, (splice tag).Runs s t (25*xs.length+13) (s.size+xs.length) ∧
      t.reg 9 = s.reg 9 ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧
      Spliced tag h g a A j i xs bs ∧ a i ∉ t.heap := by
  have lk := hc.nodeRow i (by omega)
  have mv : a i ∈ h := Finmap.mem_of_lookup_eq_some lk
  have rd : s.heap.lookup (a i) = some (ptrRow a A j i) := by
    rw [heap,Finmap.lookup_union_left mv,lk]
  let u := ((s.put 2 (.ptr (a (i-1)))).put 3 (.ptr (a (i+1)))).put 8 .nil
  have ev : enter.exec s = some u := by
    simp +decide [enter,Step.seqList,Step.exec,u,cur,rd,ptrRow,pos.ne',inside.ne,Store.put]
  have go : (enter.toRoutine 8).Runs s u 5 s.size := (Step.sound _ 8 ev).1
  have ne : ∀ m < A.length, ∀ n < A.length, m ≠ n → a m ≠ a n :=
    fun _ hm _ hn diff e => diff (hc.injective _ hm _ hn e)
  have ready : At u h f (a (i-1)) (a (i+1)) (a i)
      (ptrRow a A j (i-1)) (ptrRow a A j (i+1)) := by
    refine ⟨heap,sep,mv,hc.nodeRow _ (by omega),hc.nodeRow _ inside,
      ne _ (by omega) _ inside (by omega),ne _ (by omega) _ (by omega) (by omega),
      ne _ inside _ (by omega) (by omega),?_,?_,?_,?_⟩
    all_goals simp +decide [u,Store.put,cur]
  obtain ⟨t,g,bs,run,root,out,df,z⟩ := joinGap_runs tag ready base
    (by rw [show u.reg 1 = s.reg 1 by simp +decide [u,Store.put]]; exact pkt)
  have sz : u.size = s.size := rfl
  refine ⟨t,g,bs,(Routine.seq_runs 8 go run).mono (by omega) (by omega),
    root.trans (by simp +decide [u,Store.put]),out,df,z,?_⟩
  rw [out,Finmap.mem_union,not_or]
  exact ⟨z.gone mv,sep _ mv⟩

end Link

end DCH.Unified.Merger.PhysMergerImpl
