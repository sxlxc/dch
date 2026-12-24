module

public import DCH.Unified.Merger.TaggedBridgeSearch.Storage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

/-- Install or clear a shortcut by changing one word of one existing row. -/
theorem ptrChainTagged_set_bypass {h addr tag C jump} (hc : PtrChainTagged h addr tag ⟨C,jump⟩)
    {i : ℕ} (hi : i < C.length) (d : Bool) (target : Option ℕ)
    (legal : ∀ j, target = some j → j < C.length ∧ (if d then i < j else j < i)) :
    let old := taggedRow addr tag ⟨C,jump⟩ i
    let new := Function.update old (bypassField d) (linkWord addr target)
    let h' := h.insert (addr i) new
    PtrChainTagged h' addr tag ⟨C,setBypass jump i d target⟩ ∧
    h'.keys = h.keys ∧
    (∀ a, a ≠ addr i → h'.lookup a = h.lookup a) ∧
    ∀ f, f ≠ bypassField d → new f = old f := by
  dsimp only
  refine ⟨⟨(ptrChain_set_bypass hc.erase7 hi d target legal).1.toLayout,?_⟩,?_,
    fun a ha => Finmap.lookup_insert_of_ne _ ha,fun f hf => Function.update_of_ne hf ..⟩
  · intro j hj
    by_cases same : j = i
    · subst j
      rw [Finmap.lookup_insert]
      congr 1
      funext f
      cases d <;> fin_cases f <;> simp +decide [bypassField,taggedRow,ptrRow,setBypass]
    · have ne : addr j ≠ addr i := fun e => same (hc.injective j hj i hi e)
      rw [Finmap.lookup_insert_of_ne _ ne,hc.nodeRow j hj]
      simp [taggedRow,ptrRow,setBypass,same]
  · have mem := Finmap.mem_of_lookup_eq_some (hc.nodeRow i hi)
    ext a
    simp only [Finmap.mem_keys,Finmap.mem_insert]
    exact or_iff_right_of_imp (fun e => e.symm ▸ mem)

theorem ptrChainTagged_set_bypass_runs {R : ℕ} {s : Store R 10} {a tag A j i}
    (hc : PtrChainTagged s.heap a tag ⟨A,j⟩) (hi : i < A.length)
    (d : Bool) (target : Option ℕ)
    (legal : ∀ k, target = some k → k < A.length ∧ (if d then i < k else k < i))
    (src dst : Fin R) (base : s.reg src = .ptr (a i)) (link : s.reg dst = linkWord a target) :
    ∃ t, (rWrite src (bypassField d) dst).Runs s t 1 s.size ∧ t.reg = s.reg ∧
      t.heap.keys = s.heap.keys ∧ PtrChainTagged t.heap a tag ⟨A,setBypass j i d target⟩ ∧
      ∀ x, x ≠ a i → t.heap.lookup x = s.heap.lookup x := by
  obtain ⟨chain,keys,frame,_⟩ := ptrChainTagged_set_bypass hc hi d target legal
  refine ⟨_,rWrite_runs s src (bypassField d) dst base (hc.nodeRow i hi),rfl,?_⟩
  dsimp only
  rw [link]
  exact ⟨keys,chain,frame⟩

end DCH.Unified.Merger.TaggedBridgeSearch
