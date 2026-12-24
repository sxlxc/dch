module

public import DCH.Unified.Merger.TaggedBridgeSearch.Release
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TaggedBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch PointerBridgeSearch
open HeapFrame DCH.Unified.JoinDelete
open scoped Classical

/-- Replacement tags use offsets in the inserted segment. -/
def spliceTag (p : Patch) (tag newTag : ℕ → Word) (i : ℕ) : Word :=
  if p.kept i then tag (p.old i) else newTag (i-p.cut)

def taggedEdit (p : Patch) (b : ℕ → ℕ) (D : SymChain) (tags : ℕ → Word)
    (i : ℕ) : Patch.Edit :=
  fun f => if p.writesField i f then some (taggedRow b tags D i f) else none

variable {a b : ℕ → ℕ} {C D : SymSearchChain} {j k : Links}
  {p : Patch} {tag : ℕ → Word} {s : Store 16 10}

theorem spliceTag_insert (newTag : ℕ → Word) {i : ℕ} (hi : i < p.added) :
    spliceTag p tag newTag (p.cut+i) = newTag i := by
  simp [spliceTag,Patch.kept,hi]

theorem spliceTag_keep (newTag : ℕ → Word) {i : ℕ} (hi : p.kept i) :
    spliceTag p tag newTag i = tag (p.old i) := by simp [spliceTag,hi]

/-- Release the removed interval using the old next links, then install
the original patch mask on the surviving heap. Releases cost no row writes. -/
theorem ptrChainTagged_local_splice (hc : PtrChainTagged s.heap a tag ⟨C,j⟩)
    (sp : p.Splices a C j b D k) (layout : Layout b D k) (newTag : ℕ → Word)
    (start : s.reg 0 = cursor a C.length p.cut)
    (stop : s.reg 1 = cursor a C.length (p.cut+p.removed)) :
    ∃ t, releaseRange.Runs s t (7*p.removed+1) s.size ∧
      (∀ x, t.heap.lookup x = if x ∈ intervalKeys a p.cut (p.cut+p.removed)
        then none else s.heap.lookup x) ∧
      let xs := (p.touched D.length).toList
      let tags := spliceTag p tag newTag
      let edits := taggedEdit p b ⟨D,k⟩ tags
      let h' := Patch.install b edits t.heap xs
      PtrChainTagged h' b tags ⟨D,k⟩ ∧ xs.length ≤ p.added + 2 + p.repairs.card ∧
        h'.keys = (s.heap.keys \ intervalKeys a p.cut (p.cut+p.removed)) ∪ chainKeys b D.length ∧
        (∀ x, (∀ i ∈ xs, x ≠ b i) → h'.lookup x = t.heap.lookup x) ∧
        ∀ i ∈ xs, ∀ f, ¬ p.writesField i f → edits i f = none := by
  obtain ⟨t,run,_,frame⟩ := releaseRange_runs hc (Nat.le_add_right _ _) sp.fits
    start stop (fun _ _ _ => rfl)
  rw [Nat.add_sub_cancel_left] at run
  refine ⟨t,run,frame,?_⟩
  intro xs tags edits h'
  have valid : ∀ i ∈ xs, i < D.length := fun i hi =>
    (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  have same (i) (hi : i < D.length) (f) (skip : ¬ p.writesField i f) :
      ∃ r, t.heap.lookup (b i) = some r ∧ r f = taggedRow b tags ⟨D,k⟩ i f := by
    have keep : p.kept i := by by_contra bad; exact skip (.inl bad)
    have lt := sp.old_lt hi keep
    have outside : b i ∉ intervalKeys a p.cut (p.cut+p.removed) := by
      intro m
      obtain ⟨l,hl,eq⟩ := Finset.mem_image.mp m
      obtain ⟨l₁,l₂⟩ := Finset.mem_Ico.mp hl
      have e := hc.injective l (l₂.trans_le sp.fits) _ lt (eq.trans (sp.same i hi keep).1)
      unfold Patch.kept at keep
      unfold Patch.old at e
      split at e <;> omega
    rw [frame,ite_eq_right outside,(sp.same i hi keep).1,hc.nodeRow _ lt]
    refine ⟨_,rfl,?_⟩
    by_cases e : f = 7
    · subst f; simp [taggedRow,tags,spliceTag_keep _ keep]
    simp only [taggedRow,Function.update_of_ne e]
    exact (sp.unchanged hi f skip).symm
  have chain : PtrChainTagged h' b tags ⟨D,k⟩ := by
    refine ⟨layout,?_⟩
    intro i hi
    change i < D.length at hi
    unfold h'
    by_cases m : i ∈ xs
    · rw [Patch.install_lookup layout _ xs valid m]
      congr 1
      funext f
      unfold Patch.applyEdit edits taggedEdit
      split
      · rfl
      · rename_i skip
        obtain ⟨r,lk,eq⟩ := same i hi f skip
        rw [lk]; exact eq
    · have skip (f : Fin 10) : ¬ p.writesField i f :=
        fun w => m (Finset.mem_toList.mpr (Patch.writes_touched hi w))
      have outside : ∀ l ∈ xs, b i ≠ b l :=
        fun l hl e => m ((layout.injective i hi l (valid l hl) e).symm ▸ hl)
      obtain ⟨r,lk,_⟩ := same i hi 0 (skip 0)
      rw [Patch.install_frame _ xs _ outside,lk]
      congr 1
      funext f
      obtain ⟨v,read,eq⟩ := same i hi f (skip f)
      exact Option.some.inj (lk.symm.trans read) ▸ eq
  refine ⟨chain,?_,?_,Patch.install_frame _ xs,?_⟩
  · simpa only [xs,Finset.length_toList] using p.touched_bound D.length
  · ext x
    by_cases hit : x ∈ chainKeys b D.length
    · have mem : x ∈ h'.keys := by
        obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp hit
        exact Finmap.mem_of_lookup_eq_some (chain.nodeRow _ (Finset.mem_range.mp m))
      simp [hit,mem]
    have outside : ∀ i ∈ xs, x ≠ b i := fun i m e => hit
      (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (valid i m),e.symm⟩)
    have eq : h'.lookup x = t.heap.lookup x := Patch.install_frame _ xs x outside
    simp only [Finset.mem_union,hit,or_false,Finset.mem_sdiff,Finmap.mem_keys,
      Finmap.mem_iff,eq,frame]
    split <;> rename_i m <;> simp [m]
  · intro i _ f skip
    simp [edits,taggedEdit,skip]

end DCH.Unified.Merger.TaggedBridgeSearch
