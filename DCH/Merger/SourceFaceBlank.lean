module

public import DCH.Merger.SourceFaceTurn
public import DCH.Merger.MovingCutEdge
public import DCH.Merger.SiteEqualities
import Mathlib.Tactic

/-! The paper's flag F can be decided without knowing the owner. A blank interval in the clipped chain is exactly an interval strictly under one active shortcut. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay ApplyShortcuts Reestablish
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace
variable {l r p q v : Point} {L R D : List Point} {x : ℝ}
local notation "B" => clippedRegion (upperClosure T) H

open CreateShortcuts
variable {old : List CutGuard} {g : CutGuard} {k : Shortcut} {edge : Point → Option CutGuard}

theorem real_mem (vert : p∈upperVertices T)
    (clear : ∀k∈H,p.2≤k.height p.1) : p∈ClippedChain T H :=
  inter_extremePoints_subset_extremePoints_of_subset
    (show clippedRegion (upperClosure T) H⊆upperClosure T from fun _ m => m.1)
    ⟨mem_clippedRegion.mpr ⟨vert.1,clear⟩,vert⟩

theorem owner_range (index : Extents T H old) (m : g∈old)
    (vert : p∈upperVertices T) (above : g.cut.height p.1<p.2) : p.1∈Icc g.lo g.hi := by
  rw [←index.geometry _ m]
  obtain ⟨y,h,u⟩ := vert.1
  exact ⟨y,above.le.trans h,u⟩

theorem blank_iff (index : Extents T H old) (vert : p∈upperVertices T) (col : p.1∈Icc a b) :
    ¬Covered T H a b ↔ ∃g∈old,g.lo<a ∧ b<g.hi := by
  constructor
  · intro none
    have hidden : ∃k∈H,k.height p.1<p.2 := by
      by_contra! all_
      exact none ⟨p,real_mem vert all_,col⟩
    obtain ⟨k,m,h⟩ := hidden
    obtain ⟨g,mem,rfl⟩ := (index.members _).mp m
    refine ⟨g,mem,(turn index mem (owner_range index mem vert h) col).resolve_left ?_⟩
    exact fun ⟨q,mq,xq,_⟩ => none ⟨q,mq,xq⟩
  · rintro ⟨g,m,l,r⟩ ⟨q,vq,h⟩
    exact gap index m vq ⟨l.trans_le h.1,h.2.trans_lt r⟩

theorem outer_height (index : Extents T H old) (vert : p∈ClippedChain T H)
    (inside : InnerSpan (UpperChain T) p.1) : p.2=roof (UpperChain T) p.1 := by
  by_cases act : ∃k∈H,p.2=k.height p.1
  · obtain ⟨k,m,h⟩ := act
    have outer := on_outer_of_active vert k m h index.separate
    have graph := ((upperHull_iff_graph_or_ray p).mp outer).resolve_right (fun ray => ray.2.1 inside)
    exact ((graph_roof (upperChain_increasing T) p).mp graph).2
  push Not at act
  have v := extreme_of_strict_cuts (convex_upperClosure T) vert
    (fun k m => lt_of_le_of_ne ((mem_clippedRegion.mp vert.1).2 k m) (act k m))
  obtain ⟨span,below⟩ := closure_iff_roof.mp v.1
  exact below.antisymm (upperVertex_top v (closure_iff_roof.mpr ⟨span,le_rfl⟩))

theorem on_source (index : Extents T H old) (vert : p∈ClippedChain T H)
    (inside : InnerSpan (UpperChain T) p.1)
    (adj : Adjacent (upperVertices T) l r) (col : p.1∈Ico l.1 r.1) :
    Contact l r p :=
  ⟨col,(outer_height index vert inside).trans (edge_roof adj ⟨col.1,col.2.le⟩)⟩

end SourceFace

end DCH.Merger
