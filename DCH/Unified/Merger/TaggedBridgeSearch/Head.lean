module

public import DCH.Unified.Merger.TaggedBridgeSearch.Storage
public import DCH.Unified.Merger.PhysMergerImpl.Controls
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

open FingerTree24Mut (Step)
open PhysMergerImpl.Link (popHead)
variable {s : Store 16 10} {a : ℕ → ℕ} {tag : ℕ → Word} {A : SymSearchChain} {j : Links}

/-- Remove the whole head, including the singleton case. Incoming jumps
to the old head must already have been redirected. -/
theorem ptrChainTagged_drop_head (hc : PtrChainTagged s.heap a tag ⟨A,j⟩) (nonempty : 0 < A.length)
    (clear : ∀ i < A.length, 0 < i → ∀ d, j i d ≠ some 0) (src : s.reg 0 = .ptr (a 0)) :
    ∃ t, (popHead.toRoutine 8).Runs s t 10 s.size ∧
      t.reg 0 = (if 1 < A.length then .ptr (a 1) else .nil) ∧
      t.heap.keys = s.heap.keys.erase (a 0) ∧
      t.heap = (if 1 < A.length then
        s.heap.insert (a 1) (Function.update (taggedRow a tag ⟨A,j⟩ 1) 3 .nil)
        else s.heap).erase (a 0) ∧
      PtrChainTagged t.heap (fun i => a (i+1)) (fun i => tag (i+1)) ⟨tailChain A,tailLinks j⟩ := by
  let next := if 1 < A.length then Word.ptr (a 1) else .nil
  let g := if 1 < A.length then
    s.heap.insert (a 1) (Function.update (taggedRow a tag ⟨A,j⟩ 1) 3 .nil) else s.heap
  let t : Store 16 10 := ⟨(((s.put 1 next).put 8 .nil).put 0 next).reg,g.erase (a 0)⟩
  have rd := hc.nodeRow 0 nonempty
  have m : a 0 ∈ s.heap := Finmap.mem_of_lookup_eq_some rd
  have ev : popHead.exec s = some t := by
    by_cases live : 1 < A.length
    · have ne : a 1 ≠ a 0 := fun e => by have := hc.injective 1 live 0 nonempty e; omega
      have swap : (g.erase (a 0)) = (s.heap.erase (a 0)).insert (a 1)
          (Function.update (taggedRow a tag ⟨A,j⟩ 1) 3 .nil) := by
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
      simp +decide [popHead,Step.seqList,Step.exec,src,rd,m,t,next,live,taggedRow,ptrRow,live.ne,
        Store.put,Finmap.lookup_erase_ne ne,hc.nodeRow 1 live,swap]
    have one : A.length = 1 := by omega
    simp +decide [popHead,Step.seqList,Step.exec,src,rd,m,t,next,taggedRow,ptrRow,one,Store.put,g]
  have z : PtrChainTagged g (fun i => a (i+1)) (fun i => tag (i+1)) ⟨tailChain A,tailLinks j⟩ :=
    by
      obtain ⟨old,keep⟩ := ptrChain_drop_head hc.erase7 nonempty clear
      refine ⟨old.toLayout,?_⟩
      intro i hi
      have rd' := old.nodeRow i hi
      change i < A.length-1 at hi
      by_cases zero : i = 0
      · subst i
        have live : 1 < A.length := by omega
        unfold g
        rw [ite_eq_left live,Finmap.lookup_insert]
        rw [ite_eq_left live,Finmap.lookup_insert] at rd'
        have eq := Option.some.inj rd'
        unfold taggedRow
        dsimp only
        rw [← eq,Function.update_comm (by decide : (7 : Fin 10) ≠ 3)]
      have ne : a (i+1) ≠ a 1 :=
        fun e => zero (by have := hc.injective _ (by change _ < A.length; omega) 1 (by change _ < A.length; omega) e; omega)
      rw [keep _ ne,hc.erase7.nodeRow _ (by change _ < A.length; omega)] at rd'
      have outside : g.lookup (a (i+1)) = s.heap.lookup (a (i+1)) := by
        unfold g
        split
        · exact Finmap.lookup_insert_of_ne _ ne
        · rfl
      rw [outside,hc.nodeRow _ (by change _ < A.length; omega)]
      exact congrArg (fun r => some (Function.update r 7 (tag (i+1)))) (Option.some.inj rd')
  refine ⟨t,(Step.sound _ 8 ev).1,by simp [t,Store.put,next],?_,rfl,z.toLayout,?_⟩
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
    have := hc.injective _ (by change _ < A.length; omega) _ nonempty eq
    omega
  exact (Finmap.lookup_erase_ne ne).trans (z.nodeRow i hi)

end DCH.Unified.Merger.TaggedBridgeSearch
