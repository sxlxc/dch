module

public import DCH.Unified.Merger.PointerBridgeSearch.Adjacency
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

namespace Patch

variable {p : Patch} {a b : ℕ → ℕ} {C D : SymSearchChain} {j k : Links}
    {i : ℕ} {h : HeapFrame.Rows 10}

theorem Splices.unchanged (sp : p.Splices a C j b D k) (hi : i < D.length)
    (f : Fin 10) (skip : ¬ p.writesField i f) :
    ptrRow b D k i f = ptrRow a C j (p.old i) f := by
  have keep : p.kept i := by by_contra bad; exact skip (.inl bad)
  have pt := (sp.same i hi keep).2
  unfold ptrRow
  simp only [pt]
  fin_cases f <;> simp
  · exact sp.prev hi keep (fun e => skip (.inr (.inl ⟨e,rfl⟩)))
  · exact sp.next hi keep (fun e => skip (.inr (.inr (.inl ⟨e,rfl⟩))))
  · exact sp.links i hi keep (fun e => skip (.inr (.inr (.inr ⟨e,.inl rfl⟩)))) false
  · exact sp.links i hi keep (fun e => skip (.inr (.inr (.inr ⟨e,.inr rfl⟩)))) true

/-- A write mask on a ten-word record. A missing entry preserves that field. -/
abbrev Edit := Fin 10 → Option Word

def edit (p : Patch) (b : ℕ → ℕ) (D : SymSearchChain) (k : Links) (i : ℕ) : Edit :=
  fun f => if p.writesField i f then some (ptrRow b D k i f) else none

def applyEdit (old : Option (Fin 10 → Word)) (e : Edit) : Fin 10 → Word :=
  fun f => (e f).getD ((old.getD (fun _ => .nil)) f)

/-- One insert per listed address. This also initializes new patch rows. -/
def install (b : ℕ → ℕ) (edits : ℕ → Edit) (base : HeapFrame.Rows 10) :
    List ℕ → HeapFrame.Rows 10
  | [] => base
  | i :: is =>
    (install b edits base is).insert (b i) (applyEdit (base.lookup (b i)) (edits i))

theorem install_frame (edits : ℕ → Edit) (xs : List ℕ) (x : ℕ)
    (outside : ∀ i ∈ xs, x ≠ b i) :
    (install b edits h xs).lookup x = h.lookup x := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [install,Finmap.lookup_insert_of_ne _ (outside i List.mem_cons_self)]
    exact ih (fun j m => outside j (.tail _ m))

theorem install_lookup (layout : Layout b D k) (edits : ℕ → Edit) (xs : List ℕ)
    (valid : ∀ j ∈ xs, j < D.length) (mem : i ∈ xs) :
    (install b edits h xs).lookup (b i) =
      some (applyEdit (h.lookup (b i)) (edits i)) := by
  have hi := valid i mem
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [install]
    by_cases e : i = j
    · subst j; exact Finmap.lookup_insert _
    · have ne : b i ≠ b j := fun eq => e (layout.injective i hi j (valid _ List.mem_cons_self) eq)
      rw [Finmap.lookup_insert_of_ne _ ne]
      exact ih (fun l m => valid l (.tail _ m)) ((List.mem_cons.mp mem).resolve_left e)

theorem Splices.apply (sp : p.Splices a C j b D k) (hc : PtrChainStored h a C j)
    (hi : i < D.length) :
    applyEdit (h.lookup (b i)) (p.edit b D k i) = ptrRow b D k i := by
  funext f
  unfold applyEdit edit
  split
  · rfl
  · rename_i skip
    have keep : p.kept i := by by_contra bad; exact skip (.inl bad)
    rw [(sp.same i hi keep).1,hc.nodeRow _ (sp.old_lt hi keep)]
    exact (sp.unchanged hi f skip).symm

end Patch

/-- With shortcuts already cleared or preserved, a replacement takes at most
`added + 2` row writes. Additional shortcut sources cost one row each.
Detached records remain available to their owner for reclamation. -/
theorem ptrChain_local_splice {h a C j b D k} {p : Patch}
    (hc : PtrChainStored h a C j) (sp : p.Splices a C j b D k) (layout : Layout b D k) :
    let xs := (p.touched D.length).toList
    let h' := Patch.install b (p.edit b D k) h xs
    PtrChainStored h' b D k ∧ xs.length ≤ p.added + 2 + p.repairs.card ∧
      (∀ x, (∀ i ∈ xs, x ≠ b i) → h'.lookup x = h.lookup x) ∧
      ∀ i ∈ xs, ∀ f, ¬ p.writesField i f → p.edit b D k i f = none := by
  intro xs h'
  have valid : ∀ i ∈ xs, i < D.length := by
    intro i hi
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  refine ⟨⟨layout,?_⟩,?_,Patch.install_frame _ xs,?_⟩
  · intro i hi
    by_cases m : i ∈ xs
    · unfold h'
      rw [Patch.install_lookup layout _ xs valid m,sp.apply hc hi]
    · have skip (f : Fin 10) : ¬ p.writesField i f :=
        fun w => m (Finset.mem_toList.mpr (Patch.writes_touched hi w))
      have keep : p.kept i := by by_contra bad; exact skip 0 (.inl bad)
      have outside : ∀ l ∈ xs, b i ≠ b l :=
        fun l hl e => m ((layout.injective i hi l (valid l hl) e).symm ▸ hl)
      unfold h'
      rw [Patch.install_frame _ xs _ outside,(sp.same i hi keep).1,
        hc.nodeRow _ (sp.old_lt hi keep)]
      exact congrArg some (funext fun f => (sp.unchanged hi f (skip f)).symm)
  · simpa only [xs,Finset.length_toList] using p.touched_bound D.length
  · intro i _ f skip
    simp [Patch.edit,skip]

end DCH.Unified.Merger.PointerBridgeSearch
end
