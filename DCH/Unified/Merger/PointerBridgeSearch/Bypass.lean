module

public import DCH.Unified.Merger.PointerBridgeSearch.Storage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

def setBypass (jump : Links) (i : ℕ) (d : Bool) (target : Option ℕ) : Links :=
  fun j e => if j = i ∧ e = d then target else jump j e

def bypassField (d : Bool) : Fin 10 := if d then 6 else 5

/-- Install or clear a shortcut by changing one word of one existing row. -/
theorem ptrChain_set_bypass {h addr C jump} (hc : PtrChainStored h addr C jump)
    {i : ℕ} (hi : i < C.length) (d : Bool) (target : Option ℕ)
    (legal : ∀ j, target = some j → j < C.length ∧ (if d then i < j else j < i)) :
    let old := ptrRow addr C jump i
    let new := Function.update old (bypassField d) (linkWord addr target)
    let h' := h.insert (addr i) new
    PtrChainStored h' addr C (setBypass jump i d target) ∧
    h'.keys = h.keys ∧
    (∀ a, a ≠ addr i → h'.lookup a = h.lookup a) ∧
    ∀ f, f ≠ bypassField d → new f = old f := by
  dsimp only
  refine ⟨⟨⟨hc.injective,hc.prev_eq,hc.next_eq,?_⟩,?_⟩,?_,
    fun a ha => Finmap.lookup_insert_of_ne _ ha,fun f hf => Function.update_of_ne hf ..⟩
  · intro j hj e k hk
    unfold setBypass at hk
    split at hk
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := eq
      exact legal k hk
    · exact hc.directed j hj e k hk
  · intro j hj
    by_cases same : j = i
    · subst j
      rw [Finmap.lookup_insert]
      congr 1
      funext f
      cases d <;> fin_cases f <;> simp +decide [bypassField,ptrRow,setBypass]
    · have ne : addr j ≠ addr i := fun e => same (hc.injective j hj i hi e)
      rw [Finmap.lookup_insert_of_ne _ ne,hc.nodeRow j hj]
      simp [ptrRow,setBypass,same]
  · have mem := Finmap.mem_of_lookup_eq_some (hc.nodeRow i hi)
    ext a
    simp only [Finmap.mem_keys,Finmap.mem_insert]
    exact or_iff_right_of_imp (fun e => e.symm ▸ mem)

end DCH.Unified.Merger.PointerBridgeSearch
end
