module

public import DCH.Merger.ReestablishOpening
public import DCH.Merger.HistoricalExterior
public import DCH.Merger.GuardSiteCount
import Mathlib.Tactic

/-! Group consecutive old forward cells between equalities. A selected
junction stays strictly inside the facing region, so every interior
column of the resulting streak has the opposite strict polarity. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

structure Geometry (S T : Finset Point) (G K : Finset Shortcut) : Prop where
  gp : GeneralPosition (S∪T : Finset Point)
  dis : Disjoint S T
  front : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)
  back : ∀ k∈K, k.Local (upperClosure T) (upperClosure S)

namespace Geometry

variable (g : Geometry S T G K)
include g

theorem model (x y : Y) (e f : X) (lo : x.point=e.point) (hi : y.point=f.point) :
    RoofSite T S B K x.point.1 y.point.1 :=
  RoofSite.on_domains (by rw [Finset.union_comm]; exact g.gp) g.dis.symm g.back
    (fun _ h => ⟨x.span_pair y h,e.span_pair f (by rwa [lo,hi] at h)⟩)

theorem cross {e f : X} {x y : Y} (lo : x.point=e.point) (hi : y.point=f.point)
    (z : X) (in_ : z.point.1∈Icc e.point.1 f.point.1) :
    ∃ t : Y, t.point=z.point := by
  have span : z.point.1∈Icc x.point.1 y.point.1 := by rwa [lo,hi]
  exact z.exchange g.front g.back (g.model x y e f lo hi) span (x.span_pair y span)

theorem opposite_strict {p q : P} (sound : (Band.normal p q).Sound A) :
    Ioo p.point.1 q.point.1 ⊆ reverseZone T S K := by
  have was (c : P) : c.point∈upperClosure B := by
    rw [discretize_exact]
    exact (clipped_classification g.back (endpoint_outer c)).1.mpr (endpoint_inner c)
  intro x range
  have mem : (x,roof (UpperChain B) x)∈upperClosure B :=
    closure_iff_roof.mpr ⟨span_between (was p) (was q) (Ioo_subset_Icc_self range),le_rfl⟩
  rw [discretize_exact] at mem
  exact (interior_iff_roof.mp (forward_below sound g.gp g.dis (mem_clippedRegion.mp mem).1 range)).2

theorem selected_strict (c : PointCertificate S T G) :
    c.origin.1∈reverseZone T S K := by
  have cut : c.origin∈interior (upperClosure T) :=
    interior_mono (show clippedRegion (upperClosure T) G ⊆ upperClosure T from
      fun _ m => (mem_clippedRegion.mp m).1) c.inside
  have mem : c.origin∈upperClosure B := by
    rw [discretize_exact]
    exact (clipped_classification g.back (interior_subset cut)).1.mpr (endpoint_inner (.selected c))
  change roof (UpperChain B) c.origin.1 < roof (UpperChain T) c.origin.1
  have bound_ : roof (UpperChain B) c.origin.1 ≤ roof (UpperChain S) c.origin.1 := by
    have low : (c.origin.1,roof (UpperChain B) c.origin.1)∈upperClosure B :=
      closure_iff_roof.mpr ⟨(closure_iff_roof.mp mem).1,le_rfl⟩
    rw [discretize_exact] at low
    exact (closure_iff_roof.mp (mem_clippedRegion.mp low).1).2
  exact bound_.trans_lt ((RoofSite.vertex_height c.rays.vertex).symm.trans_lt (interior_iff_roof.mp cut).2)

theorem extend {e : X} {p q : P} (start : ∀ z, p=.equality z → e=z)
    (old : Ioo e.point.1 p.point.1 ⊆ reverseZone T S K)
    (sound : (Band.normal p q).Sound A) :
    Ioo e.point.1 q.point.1 ⊆ reverseZone T S K := by
  intro x range
  rcases lt_trichotomy x p.point.1 with before|same|after
  · exact old ⟨range.1,before⟩
  · cases p with
    | equality f =>
      have pos := range.1.trans_eq same
      rw [start f rfl] at pos
      exact (lt_irrefl _ pos).elim
    | selected c => exact same.symm ▸ g.selected_strict c
  · exact g.opposite_strict sound ⟨after,range.2⟩

end Geometry

end Exchange

end DCH.Merger
