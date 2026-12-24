module

public import DCH.Unified.Merger.PhysMergerImpl.Indexed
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

def single (i n : ℕ) : Patch := ⟨i,1,n,∅⟩

variable {h g : Rows 10} {a b : ℕ → ℕ} {A D : SymSearchChain} {j k : Links}
    {i : ℕ} {tag : Tag} {xs : List Point} {bs : List ℕ}

/-- After incoming shortcuts have been cleared, the physical packet loop
implements the local pointer patch on every new and surviving position. -/
theorem Spliced.stored (z : Spliced tag h g a A j i xs bs)
    (hc : PtrChainStored h a A j) (pos : 0 < i) (inside : i+1 < A.length)
    (sp : (single i xs.length).Splices a A j b D k)
    (layout : Layout b D k) (align : Matches b D k i tag xs bs) :
    PtrChainStored g b D k := by
  have len : D.length = A.length - 1 + xs.length := sp.length
  have bound : i + xs.length < D.length := by omega
  have left : (single i xs.length).old (i-1) = i-1 := by
    simp [Patch.old,single,show i-1 < i by omega]
  have right : (single i xs.length).old (i+xs.length) = i+1 := by
    simp [Patch.old,single]
  have l := (sp.same (i-1) (by omega) (.inl (by exact Nat.sub_lt pos (by decide)))).1
  have r := (sp.same (i+xs.length) bound (.inr le_rfl)).1
  rw [left] at l
  rw [right] at r
  unfold Spliced at z
  obtain ⟨first,last,fresh⟩ := cells_index (g:=g) pos bound align (by rw [l,r]; exact z.body)
  have lp := z.left
  have rp := z.right
  rw [← r,first,← l] at lp
  rw [← l,last,← r] at rp
  refine ⟨layout,?_⟩
  intro n hn
  by_cases lo : n = i-1
  · subst n
    rw [lp]
    congr 1
    funext f
    by_cases eq : f = 4
    · subst f
      rw [forward,Function.update_self]
      change _ = if i-1+1 = D.length then Word.nil else Word.ptr (b (i-1+1))
      rw [Nat.sub_add_cancel pos,ite_eq_right (by omega)]
    rw [forward,Function.update_of_ne eq]
    have same := sp.unchanged hn f (by
      simp only [Patch.writesField,Patch.kept,single,Finset.notMem_empty]
      grind)
    rw [left] at same
    exact same.symm
  by_cases hi : n = i+xs.length
  · subst n
    rw [rp]
    congr 1
    funext f
    by_cases eq : f = 3
    · subst f
      rw [backward,Function.update_self]
      change _ = if i+xs.length = 0 then Word.nil else Word.ptr (b (i+xs.length-1))
      rw [ite_eq_right (by omega)]
    rw [backward,Function.update_of_ne eq]
    have same := sp.unchanged hn f (by
      simp only [Patch.writesField,Patch.kept,single,Finset.notMem_empty]
      grind)
    rw [right] at same
    exact same.symm
  by_cases within : i ≤ n ∧ n < i+xs.length
  · exact fresh n within.1 within.2
  have kept : (single i xs.length).kept n := by unfold Patch.kept single; dsimp; omega
  have old := sp.old_lt hn kept
  have eq := (sp.same _ hn kept).1
  have m : b n ∈ h := eq ▸ Finmap.mem_of_lookup_eq_some (hc.nodeRow _ old)
  have diff : b n ≠ a i := by
    rw [eq]
    intro e
    have bad := hc.injective _ old _ (by omega) e
    change (if n < i then n else n - xs.length + 1) = i at bad
    split at bad <;> omega
  rw [z.keep _ m (by rw [← l]; exact fun e => lo (layout.injective _ hn _ (by omega) e))
    (by rw [← r]; exact fun e => hi (layout.injective _ hn _ bound e)) diff]
  obtain ⟨patched,_,frame,_⟩ := ptrChain_local_splice hc sp layout
  refine Eq.trans (frame (b n) ?_).symm (patched.nodeRow _ hn)
  intro t ht e
  have band := Finset.mem_filter.mp (Finset.mem_toList.mp ht)
  have same := layout.injective _ hn t band.2 e
  have window := band.1
  simp [single,Finset.mem_Ico] at window
  omega

end Link

end DCH.Unified.Merger.PhysMergerImpl
