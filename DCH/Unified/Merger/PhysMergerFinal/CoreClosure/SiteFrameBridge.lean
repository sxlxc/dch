module
public import DCH.Unified.Merger.SpineBack.SiteFrame
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SlabWrites
import Mathlib.Tactic

@[expose] public section
namespace DCH.Unified.Merger.PhysMergerFinal.CoreClosure
open PointerMachine DisjointCore DisjointCoreBack SpineBack
open GuardWindow Queue GuardWindowBridge Schedule
open TieBookWrapper (Heap)

theorem separate_of_disjoint {l : Segment} {i : ℕ}
    (anchor : i ∉ (Anchor.batch l.fresh).map Prod.fst)
    (index : i ∉ l.updates.map Reindex.Update.row) : Separate l i :=
  ⟨fun _ hit => anchor (List.mem_map_of_mem hit),
    fun _ hit eq => index (eq ▸ List.mem_map_of_mem hit)⟩

theorem slabUntouched_of_disjoint {p : Slab.Plan} {f : Heap} {i : ℕ}
    (live : i ∈ f) (off : i ∉ p.writeRows) : Slab.Untouched p f i := by
  refine ⟨live, ?_, ?_, ?_, ?_⟩ <;> intro hit <;> apply off <;>
    simp [Slab.Plan.writeRows, hit]

/-- The segment checks apply to the witnesses in the joined execution.
Equal bank arguments alone do not specify their write footprints. -/
theorem siteFrame_of_disjoint {p : Plan} {ls : List ℕ}
    (events : ls.Disjoint (p.events.map Event.slot))
    (boxes : ls.Disjoint (dividers p.events))
    (sitesApart : ls.Disjoint (sites p.jobs))
    (away : ∀ i ∈ ls, Away p.x i)
    (table : ∀ qs rs g tab, Rerouted p.events p.frame g qs rs → JobTable p.x g tab p.jobs →
      ∀ i ∈ ls, OutsideTable p.x tab i)
    (slabs : ∀ qs rs h f u b, Bridged p qs rs h → CutInput p.left p.right h f →
      Slab.Result p.left 6 f u → Slab.Ready p.right u b →
      ∀ i ∈ ls, Slab.Untouched p.left f i ∧ Slab.Untouched p.right b i)
    (anchors : ∀ qs rs g l r, WithCuts p qs rs g → Segment.Ready l g →
      Segment.Ready r (l.result 4 g) → siteArgs l r = siteArgs p.west p.east →
      l.fresh.length + r.fresh.length = p.count →
      (ls.Disjoint ((Anchor.batch l.fresh).map Prod.fst) ∧
       ls.Disjoint (l.updates.map Reindex.Update.row)) ∧
      (ls.Disjoint ((Anchor.batch r.fresh).map Prod.fst) ∧
       ls.Disjoint (r.updates.map Reindex.Update.row))) : SiteFrame p ls := by
  refine ⟨fun i m => ⟨events m, boxes m, away i m, sitesApart m⟩, table, slabs, ?_⟩
  intro qs rs g l r cuts left right args count i m
  obtain ⟨⟨la, li⟩, ⟨ra, ri⟩⟩ := anchors qs rs g l r cuts left right args count
  exact ⟨separate_of_disjoint (la m) (li m), separate_of_disjoint (ra m) (ri m)⟩

end DCH.Unified.Merger.PhysMergerFinal.CoreClosure
