module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCells
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCutBody
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphResident
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphPlacement
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

theorem AdjacentRun.Processed.pieces
    (p : Processed x (rinse h us) root d us dst g t gone)
    (a : Relabeled x dst) (kept : a.Retained gone) (safe : SafeLines x gone)
    (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (sub : us ⊆ x.lane d) (free : dst.Unanchored)
    (raw : Raw dst root (a.table tab) (repinned job us g)) :
    Pieces dst (GraphRows.body dst (repinned job us g)) := by
  refine ⟨?_,?_,raw.unique_body,mapped_keys ..,a.hull_subset live.graph.hull,
    a.hull_addresses.symm ▸ live.graph.simple,free,?_⟩
  · intro b
    have layers := p.layers (job:=job) a live ov sub b
    exact ⟨p.cells a live ov sub free raw b,p.tagged a live ov sub b,
      layers,Codec.cut_chain layers⟩
  · intro b
    apply a.resident kept safe (live.graph.resident b)
    intro z mz i n
    exact p.siteRows a live ov sub (List.mem_flatMap.mpr ⟨_,mem_both mz,n⟩)
  intro v mv i mi
  obtain ⟨b,mb⟩ : ∃ b, v ∈ dst.lane b :=
    (List.mem_append.mp mv).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  have side : v.side = b := by
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp mb
    exact ((p.state.lanes b).cells n hn).1
  rw [side]
  exact p.state.marks b v mb i mi

theorem AdjacentRun.Processed.graph
    (p : Processed x (rinse h us) root d us dst g t gone)
    (a : Relabeled x dst) (kept : a.Retained gone) (safe : SafeLines x gone)
    (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (sub : us ⊆ x.lane d) (free : x.Unanchored) (idx : x.SiteIndex)
    (header : h.lookup root = some (headerRow x)) :
    let finalHeap := repinned job us g
    LiveGraph dst root (GraphRows.base dst root finalHeap)
      (GraphRows.placed dst root (a.table tab) finalHeap) (a.table tab) := by
  have raw := p.newRaw (job:=job) a live.graph (raw_of_graph live ov header) sub
  have parts := p.pieces a kept safe live ov sub (a.free free) raw
  have hits := a.hits kept p.state safe live
  have fresh : root ∉ GraphRows.body dst (repinned job us g) := by
    rw [←Finmap.mem_keys,parts.cover,List.mem_toFinset]
    exact raw.head_free
  exact ⟨(parts.of_resident (a.index idx) hits).mount fresh,raw.placement,
    a.contacts live,a.exact_origins live,hits⟩

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
