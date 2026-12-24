module

public import DCH.Merger.VertexCutArray
public import DCH.Merger.InitialReal
import Mathlib.Tactic

/-! Materialize the complete initial clipped chain including the streaks
adjacent to the outer vertical sides. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open scoped Classical

theorem initial_real_clipped {A B : List Point} (legal : (Inputs.mk A B).Legal)
    (gp : GeneralPosition (A.toFinset ∪ B.toFinset : Finset Point)) (apart : Disjoint A.toFinset B.toFinset) :
    ∃ out : Batch, (initialReal A B).1=some out ∧
      (applyVertexCuts out.cuts B).1=UpperChain (discretize B.toFinset out.cuts.toFinset) ∧
      (initialReal A B).2+(applyVertexCuts out.cuts B).2 ≤ 52*(A.length+B.length)+2*out.cuts.length+37 := by
  obtain ⟨out,done,cost,_,_,_,dis,_⟩ := initialReal_correct legal gp apart
  have src : ∃ G : List ColumnBand, out.cuts=(MarkerGap.scan G B).1 := by
    cases res : initializeSelected A B with
    | mk op k =>
      cases op with
      | none => simp [initialReal,res] at done
      | some V =>
        simp only [initialReal,res,Option.some.injEq] at done
        exact ⟨(selectBands (realBands A B) V).1,done ▸ rfl⟩
  obtain ⟨G,eq⟩ := src
  have val : B=UpperChain B.toFinset := legal.2
  have sorted : B.Pairwise (fun a b => a.1 < b.1) := val.symm ▸ upperChain_increasing _
  obtain ⟨ends,ord⟩ := scan_cut_endpoints G B sorted
  rw [←eq] at ends ord
  have list (k : Shortcut) (h : k ∈ out.cuts) : k.left ∈ upperVertices B.toFinset ∧ k.right ∈ upperVertices B.toFinset := by
    obtain ⟨l,r⟩ := ends k h
    exact ⟨mem_upperChain.mp (val ▸ l),mem_upperChain.mp (val ▸ r)⟩
  have chain := applyVertexCuts_chain out.cuts ord list dis
  have work := applyVertexCuts_cost out.cuts B
  exact ⟨out,done,by rwa [←val] at chain,by omega⟩

end DCH.Merger.Overlay
