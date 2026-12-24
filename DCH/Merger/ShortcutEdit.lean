module

public import DCH.Merger.ApplyShortcuts
import Mathlib.Tactic

/-! Legal replacements that keep their exposed point are exactly singleton
no-ops. All remaining public replacements have a genuine splice view. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

theorem chain_eq_closure {S T : Finset Point} (same : upperClosure S=upperClosure T) : UpperChain S=UpperChain T := by
  have equal : vertexFinset S=vertexFinset T := by ext p;simp only [mem_vertexFinset,upperVertices,same]
  simp only [UpperChain,equal]

theorem LegalReplace.singleton_of_mem {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (old : I.Legal) (edit : LegalReplace I d p L) (kept : p∈L) : L=[p] ∧ I.replace d p L=I := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem edit.present
  have order := (BaseChain.of_canonical (old.side_canonical d)).increasing
  rw [eq] at order
  have no : p∉pre := fun mem => ((List.pairwise_append.mp order).2.2 p mem p List.mem_cons_self).false
  have raw : (I.replace d p L).side d=splice p L (I.side d) := by cases d <;> rfl
  have after := raw.trans (eq ▸ splice_at p L pre post no)
  have sub : ((I.side d).toFinset : Set Point)⊆((I.replace d p L).side d).toFinset := by
    intro q mem
    change q ∈ (I.side d).toFinset at mem
    change q ∈ ((I.replace d p L).side d).toFinset
    simp only [eq,List.mem_toFinset,List.mem_append,List.mem_cons] at mem
    simp only [after,List.mem_toFinset,List.mem_append]
    rcases mem with h|rfl|h <;> tauto
  have same := (upperClosure_mono sub).antisymm edit.shrinking
  have fixed := (old.side_canonical d).trans ((chain_eq_closure same).trans (edit.result.side_canonical d).symm)
  have seq : pre++([p]++post)=pre++(L++post) := by simpa [eq,after,List.append_assoc] using fixed
  have singleton := (List.append_left_inj post).mp ((List.append_right_inj pre).mp seq)
  refine ⟨singleton.symm,?_⟩
  change I.write d (splice p L (I.side d))=I
  rw [raw.symm.trans fixed.symm]
  cases d <;> rfl

end DCH.Merger
