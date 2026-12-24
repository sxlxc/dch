module

public import DCH.Unified.Merger.PhysMergerImpl.Segment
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

variable {h f : Rows 10} {a : ℕ → ℕ} {A : SymSearchChain} {j : Links} {s : Mem}

/-- Change a bypass through a physical field write. -/
theorem set_runs (hc : PtrChainStored h a A j) {i : ℕ} (hi : i < A.length)
    (d : Bool) (target : Option ℕ)
    (legal : ∀ k, target = some k → k < A.length ∧ (if d then i < k else k < i))
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (src : s.reg 0 = .ptr (a i)) (dst : s.reg 1 = linkWord a target) :
    ∃ t g, (rWrite 0 (bypassField d) 1).Runs s t 1 s.size ∧ t.reg = s.reg ∧
      t.heap = g ∪ f ∧ g.Disjoint f ∧ g.keys = h.keys ∧
      PtrChainStored g a A (setBypass j i d target) ∧
      ∀ x, x ≠ a i → g.lookup x = h.lookup x := by
  have lk := hc.nodeRow _ hi
  have m : a i ∈ h := Finmap.mem_of_lookup_eq_some lk
  have rd : s.heap.lookup (a i) = some (ptrRow a A j i) := by
    rw [heap,Finmap.lookup_union_left m,lk]
  obtain ⟨z,keys,keep,_⟩ := ptrChain_set_bypass hc hi d target legal
  refine ⟨_,_,rWrite_runs s 0 (bypassField d) 1 src rd,rfl,?_,
    rows_disjoint_insert_left sep (sep _ m),keys,z,keep⟩
  change s.heap.insert _ _ = _
  rw [heap,Finmap.insert_union,dst]

def popHead : Step 16 10 := .seqList [.read 0 4 1,.free 0,.clear 8,
  .ifEq 1 8 .skip (.write 1 3 8),.copy 1 0]

/-- Remove the whole head, including the singleton case. Incoming jumps
to the old head must already have been redirected. -/
theorem popHead_runs (hc : PtrChainStored s.heap a A j) (nonempty : 0 < A.length)
    (clear : ∀ i < A.length, 0 < i → ∀ d, j i d ≠ some 0) (src : s.reg 0 = .ptr (a 0)) :
    ∃ t, (popHead.toRoutine 8).Runs s t 10 s.size ∧
      t.reg 0 = (if 1 < A.length then .ptr (a 1) else .nil) ∧
      t.heap.keys = s.heap.keys.erase (a 0) ∧
      PtrChainStored t.heap (fun i => a (i+1)) (tailChain A) (tailLinks j) := by
  let next := if 1 < A.length then Word.ptr (a 1) else .nil
  let g := if 1 < A.length then
    s.heap.insert (a 1) (Function.update (ptrRow a A j 1) 3 .nil) else s.heap
  let t : Mem := ⟨(((s.put 1 next).put 8 .nil).put 0 next).reg,g.erase (a 0)⟩
  have rd := hc.nodeRow 0 nonempty
  have m : a 0 ∈ s.heap := Finmap.mem_of_lookup_eq_some rd
  have ev : popHead.exec s = some t := by
    by_cases live : 1 < A.length
    · have ne : a 1 ≠ a 0 := fun e => by have := hc.injective 1 live 0 nonempty e; omega
      have swap : (g.erase (a 0)) = (s.heap.erase (a 0)).insert (a 1)
          (Function.update (ptrRow a A j 1) 3 .nil) := by
        apply Finmap.ext_lookup
        intro x
        by_cases e : x = a 0
        · subst x; rw [Finmap.lookup_erase,Finmap.lookup_insert_of_ne _ ne.symm,Finmap.lookup_erase]
        rw [Finmap.lookup_erase_ne e]
        unfold g
        rw [ite_eq_left live]
        by_cases k : x = a 1
        · subst x; simp
        rw [Finmap.lookup_insert_of_ne _ k,Finmap.lookup_insert_of_ne _ k,Finmap.lookup_erase_ne e]
      simp +decide [popHead,Step.seqList,Step.exec,src,rd,m,t,next,live,ptrRow,live.ne,
        Store.put,Finmap.lookup_erase_ne ne,hc.nodeRow 1 live,swap]
    have one : A.length = 1 := by omega
    simp +decide [popHead,Step.seqList,Step.exec,src,rd,m,t,next,ptrRow,one,Store.put,g]
  have z : PtrChainStored g (fun i => a (i+1)) (tailChain A) (tailLinks j) :=
    (ptrChain_drop_head hc nonempty clear).1
  refine ⟨t,(Step.sound _ 8 ev).1,by simp [t,Store.put,next],?_,z.toLayout,?_⟩
  · change (g.erase _).keys = _
    rw [Finmap.keys_erase]
    unfold g
    split
    · rename_i live
      rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some (hc.nodeRow 1 live))]
    rfl
  intro i hi
  have ne : a (i+1) ≠ a 0 := by
    change i < A.length-1 at hi
    intro eq
    have := hc.injective _ (by omega) _ nonempty eq
    omega
  exact (Finmap.lookup_erase_ne ne).trans (z.nodeRow i hi)

end Link

end DCH.Unified.Merger.PhysMergerImpl
