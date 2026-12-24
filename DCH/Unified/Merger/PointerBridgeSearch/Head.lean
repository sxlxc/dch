module

public import DCH.Unified.Merger.PointerBridgeSearch.Splice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

def tailChain (C : SymSearchChain) : SymSearchChain :=
  ⟨C.length-1, fun i => { C.node (i+1) with
    prev := if i = 0 then none else (C.node (i+1)).prev }⟩

def tailLinks (j : Links) : Links := fun i d => (j (i+1) d).map Nat.pred

def dropFirst : Patch := ⟨0,1,0,∅⟩

/-- After clearing incoming shortcuts, deleting the head changes only the
predecessor word of the new head. A singleton needs no surviving row edit. -/
theorem ptrChain_drop_head {h a C j} (hc : PtrChainStored h a C j)
    (nonempty : 0 < C.length)
    (clear : ∀ i < C.length, 0 < i → ∀ d, j i d ≠ some 0) :
    let h' := if 1 < C.length then
        h.insert (a 1) (Function.update (ptrRow a C j 1) 3 .nil)
      else h
    PtrChainStored h' (fun i => a (i+1)) (tailChain C) (tailLinks j) ∧
      ∀ x, x ≠ a 1 → h'.lookup x = h.lookup x := by
  intro h'
  have sp : dropFirst.Splices a C j (fun i => a (i+1)) (tailChain C) (tailLinks j) := by
    refine ⟨nonempty,rfl,fun i _ _ => ⟨rfl,rfl⟩,?_⟩
    intro i hi _ _ d
    change i < C.length-1 at hi
    change linkWord _ ((j (i+1) d).map Nat.pred) = linkWord a (j (i+1) d)
    cases e : j (i+1) d with
    | none => rfl
    | some l =>
      cases l with
      | zero => exact (clear _ (by omega) (by omega) d e).elim
      | succ => rfl
  have layout : Layout (fun i => a (i+1)) (tailChain C) (tailLinks j) := by
    constructor
    · intro i hi l hl eq
      change i < C.length-1 at hi
      change l < C.length-1 at hl
      exact Nat.add_right_cancel (hc.injective (i+1) (by omega) (l+1) (by omega) eq)
    · intro i hi
      change i < C.length-1 at hi
      cases i with
      | zero => rfl
      | succ i => simpa [tailChain] using hc.prev_eq (i+1+1) (by omega)
    · intro i hi
      change i < C.length-1 at hi
      have eq : i+1 = C.length-1 ↔ i+1+1 = C.length := by omega
      simp only [tailChain,eq,hc.next_eq (i+1) (by omega)]
    · intro i hi d l e
      change i < C.length-1 at hi
      obtain ⟨m,hm,rfl⟩ := Option.map_eq_some_iff.mp e
      have ne : m ≠ 0 := fun z => clear (i+1) (by omega) (by omega) d (z ▸ hm)
      obtain ⟨lt,dir⟩ := hc.directed (i+1) (by omega) d m hm
      change m.pred < C.length-1 ∧ _
      cases d <;> simp only [Nat.pred_eq_sub_one,Bool.false_eq_true,↓reduceIte] at dir ⊢ <;> omega
  have frame (x : ℕ) (ne : x ≠ a 1) : h'.lookup x = h.lookup x := by
    unfold h'
    split
    · exact Finmap.lookup_insert_of_ne _ ne
    · rfl
  refine ⟨⟨layout,?_⟩,frame⟩
  intro i hi
  have old := sp.old_lt hi (Or.inr (Nat.zero_le i))
  have rel := sp.unchanged hi
  change i+1 < C.length at old
  by_cases zero : i = 0
  · subst i
    unfold h'
    rw [ite_eq_left old,Finmap.lookup_insert]
    congr 1
    funext f
    by_cases field : f = 3
    · subst f
      rw [Function.update_self]
      rfl
    rw [Function.update_of_ne field]
    exact (rel f (by simp [Patch.writesField,Patch.kept,dropFirst,field])).symm
  · have ne : a (i+1) ≠ a 1 :=
      fun eq => zero (by have := hc.injective _ old 1 (by omega) eq; omega)
    rw [frame _ ne,hc.nodeRow _ old]
    exact congrArg some (funext fun f =>
      (rel f (by simp [Patch.writesField,Patch.kept,dropFirst,zero])).symm)

end DCH.Unified.Merger.PointerBridgeSearch
end
