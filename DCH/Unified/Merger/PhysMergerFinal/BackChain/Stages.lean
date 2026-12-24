module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SlabWrites
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SiteWrites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine HeapFrame DisjointCore DisjointCoreBack
open TieBookWrapper (Heap)

variable {p : Plan}

/-- Discharge the two cut obligations with independent lookup agreements.
The second comparison uses the actual left renewal result. -/
theorem cutInput_of_disjoint {h₀ h₁ : Heap} {bL aL fL bR aR fR : Heap}
    (left : Slab.Footprint p.left h₀ bL aL fL) (right : Slab.Footprint p.right h₁ bR aR fR)
    (keepLeft : ∀ qs rs h, Bridged p qs rs h → Agrees h₀ h (Slab.readRows p.left bL aL fL))
    (keepRight : ∀ qs rs h, Bridged p qs rs h → ∀ f u, Slab.Result p.left 6 f u →
      Agrees h₁ u (Slab.readRows p.right bR aR fR)) :
    ∀ qs rs h, Bridged p qs rs h → ∃ f, CutInput p.left p.right h f := by
  intro qs rs h bridged
  obtain ⟨f, ready⟩ := Slab.Ready.frame_preserve left (keepLeft qs rs h bridged)
  exact ⟨f, ready, fun u out => Slab.Ready.frame_preserve right (keepRight qs rs h bridged f u out)⟩

/-- Instantiate the site stage with the original plans. East's reference heap
can be taken before or after the west splice, as dictated by its read footprint. -/
theorem sites_of_disjoint {h₀ h₁ : Heap}
    (west : p.west.Ready h₀) (east : p.east.Ready h₁)
    (keepWest : ∀ qs rs g, WithCuts p qs rs g → Agrees h₀ g p.west.readRows)
    (keepEast : ∀ qs rs g, WithCuts p qs rs g → Agrees h₁ (p.west.result 4 g) p.east.readRows) :
    ∀ qs rs g, WithCuts p qs rs g →
      ∃ l r, Segment.Ready l g ∧ Segment.Ready r (l.result 4 g) ∧
        siteArgs l r = siteArgs p.west p.east ∧ l.fresh.length + r.fresh.length = p.count := by
  intro qs rs g done
  exact ⟨p.west,p.east,west.frame_preserve (keepWest qs rs g done),
    east.frame_preserve (keepEast qs rs g done),rfl,rfl⟩

/-- If the right slab's rows belong to the persistent part of the left
slab, only the left publication's write footprint needs to be excluded. -/
theorem cutInput_of_separated_renewal {h₀ h₁ : Heap} {bL aL fL bR aR fR : Heap}
    (left : Slab.Footprint p.left h₀ bL aL fL) (right : Slab.Footprint p.right h₁ bR aR fR)
    (keepLeft : ∀ qs rs h, Bridged p qs rs h → Agrees h₀ h (Slab.readRows p.left bL aL fL))
    (keepPayload : ∀ qs rs h, Bridged p qs rs h → ∀ f, Slab.Ready p.left h f →
      Slab.readRows p.right bR aR fR ⊆ f.keys ∧ Agrees h₁ f (Slab.readRows p.right bR aR fR))
    (apart : Disjoint (Slab.readRows p.right bR aR fR) p.left.writeRows) :
    ∀ qs rs h, Bridged p qs rs h → ∃ f, CutInput p.left p.right h f := by
  intro qs rs h bridged
  obtain ⟨f,ready⟩ := Slab.Ready.frame_preserve left (keepLeft qs rs h bridged)
  obtain ⟨live,keep⟩ := keepPayload qs rs h bridged f ready
  exact ⟨f,ready,fun _ out => Slab.Ready.frame_preserve right
    (fun i m => (out.agrees live apart i m).trans (keep i m))⟩

/-- When the west splice writes outside the east read footprint, both
reference segments can be taken on the heap produced by archive linking. -/
theorem sites_of_separated_segments {h : Heap}
    (west : p.west.Ready h) (east : p.east.Ready h)
    (keepWest : ∀ qs rs g, WithCuts p qs rs g → Agrees h g p.west.readRows)
    (keepEast : ∀ qs rs g, WithCuts p qs rs g → Agrees h g p.east.readRows)
    (apart : Disjoint p.east.readRows p.west.writeRows) :
    ∀ qs rs g, WithCuts p qs rs g →
      ∃ l r, Segment.Ready l g ∧ Segment.Ready r (l.result 4 g) ∧
        siteArgs l r = siteArgs p.west p.east ∧ l.fresh.length + r.fresh.length = p.count :=
  sites_of_disjoint west east keepWest fun qs rs g done i m =>
    (p.west.result_agrees 4 g p.east.readRows apart i m).trans (keepEast qs rs g done i m)

#print axioms cutInput_of_disjoint
#print axioms sites_of_disjoint
#print axioms cutInput_of_separated_renewal
#print axioms sites_of_separated_segments

end DCH.Unified.Merger.PhysMergerFinal.BackChain
