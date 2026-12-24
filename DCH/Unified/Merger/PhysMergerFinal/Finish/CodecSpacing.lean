module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRoof
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPair
import Mathlib.Tactic

/-! The deep edit preserves the guard markers and spacing on both orientations. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Set Overlay Historical Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {left right : Point} {view : SpliceView} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData} {k : Shortcut}
  {q a b : Point} {z : SiteData}


namespace Cover
variable (m : Cover S V T H L view left right)
include m

open GuardIndex

theorem spaced (spacing : ArchiveSpacing τ S V H ss) :
    ArchiveSpacing τ S T H ss := by
  obtain ⟨Q,X,origins,all,sep⟩ := spacing
  refine ⟨Q.image m.chosen,X.image m.forward,?_,?_,?_⟩
  · rw [Finset.image_image];exact origins
  · intro e
    rw [Finset.image_image]
    exact all (m.backward e)
  have es : fields (Q.image m.chosen) (X.image m.forward) = fields Q X := by
    simp only [GuardIndex.fields,MarkerGap.selectedMarkers,Finset.image_image]
    rfl
  rw [es]
  unfold SpliceView.SpacedOn forwardZone ClippedChain
  rw [m.discretized,m.same]
  exact sep

theorem reverse_zone (pre : view.prefixPart ≠ []) (ma : a ∈ ClippedChain S L)
    (mb : b ∈ ClippedChain S L) (sub : Icc a.1 b.1 ⊆ forwardZone T S L) :
    Icc a.1 b.1 ⊆ forwardZone V S L := by
  intro x hx
  change roof (UpperChain V) x ≤ roof (UpperChain (discretize S L)) x
  have below : roof (UpperChain T) x ≤ roof (UpperChain (discretize S L)) x := sub hx
  by_cases side : x < left.1 ∨ right.1 < x
  · rwa [m.same_roof pre side]
  push Not at side
  have member {a : Point} (h : a ∈ ClippedChain S L) : a ∈ upperClosure (discretize S L) := by
    rw [discretize_exact]
    exact h.1
  have roofS : (x,roof (UpperChain (discretize S L)) x) ∈ upperClosure (discretize S L) :=
    closure_iff_roof.mpr ⟨span_between (member ma) (member mb) hx,le_rfl⟩
  rw [discretize_exact] at roofS
  exact ((m.shield_new roofS.1 side).not_ge below).elim

theorem reverse_spacing (pre : view.prefixPart ≠ []) (spacing : ArchiveSpacing τ V S L ss) :
    ArchiveSpacing τ T S L ss := by
  obtain ⟨Q,X,origins,all,sep⟩ := spacing
  refine ⟨Q.image m.opposite,X.image m.across,?_,?_,?_⟩
  · rw [Finset.image_image];exact origins
  · intro e
    rw [Finset.image_image]
    exact all (m.previous e)
  have es : fields (Q.image m.opposite) (X.image m.across) = fields Q X := by
    simp only [GuardIndex.fields,MarkerGap.selectedMarkers,Finset.image_image,Function.comp_def,opposite,
      ReverseWing.left_exit,ReverseWing.right_exit]
    rfl
  rw [es]
  intro a ma b mb c mc d md e me ab bc cd de sub
  exact sep a ma b mb c mc d md e me ab bc cd de (m.reverse_zone pre ma me sub)

end Cover

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
