module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseUnmodified
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOverlay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPatchTable
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOverlay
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

theorem raw_of_graph (live : LiveGraph x root base placedHeap tab)
    (ov : SpineOverlay x placedHeap h) (header : h.lookup root = some (headerRow x)) :
    Raw x root tab h := by
  refine ⟨Codec.live_nodup live,ov.keys.trans live.cover,header,?_,?_,?_⟩
  · intro v mv
    obtain ⟨r,rd,eq⟩ := Codec.prior_read live ov (live.placed.rows v (List.mem_toFinset.mpr mv))
    have off : (tab v).addr ∉ SpineCore.Extract.area x := by
      intro hit
      apply live.placed.fresh v (List.mem_toFinset.mpr mv)
      rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
      exact .tail _ (area_body hit)
    rw [rewind_off off] at eq
    exact eq ▸ rd
  · intro v mv
    obtain ⟨⟨_,lk,pointer,_⟩,_⟩ := live.placed.indexed live.graph mv (List.mem_toFinset.mpr mv)
    obtain ⟨r,rd,eq⟩ := Codec.prior_read live ov lk
    have nd : x.bodyIds.Nodup := (List.nodup_cons.mp live.graph.unique).2
    rw [rewind_off (address_off nd mv)] at eq
    exact ⟨_,rd,eq.symm ▸ pointer⟩
  exact fun v m => Codec.prior_read live ov (live.placed.cache v (List.mem_toFinset.mpr m))

theorem Relabeled.header (a : Relabeled x dst) (six : j ≠ 6) (seven : j ≠ 7) :
    headerRow dst j = headerRow x j := by
  have eq (b) : (dst.archive b).map SiteData.addr = (x.archive b).map SiteData.addr := by
    rw [a.archive,List.map_map];rfl
  have l (b) : (dst.lane b).map Loc.addr = (x.lane b).map Loc.addr := by
    rw [a.lane,List.map_map];rfl
  have n (b) : (dst.lane b).map Loc.node = (x.lane b).map Loc.node := by
    rw [a.lane,List.map_map];rfl
  rw [DisjointCore.headerRow,DisjointCore.headerRow,a.hull,List.map_map,eq,eq,l,l,n,n]
  fin_cases j <;> simp <;> first | rfl | contradiction

theorem inventory (raw : Raw x root tab h) : Inventory h (x.liveIds root tab) :=
  Inventory.from_keys raw.cover raw.nd

theorem AdjacentRun.Processed.live_ids
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (graph : Graph x root base) (raw : Raw x root tab h) :
    Inventory (repinned job us g) (dst.liveIds root (a.table tab)) := by
  rw [Data.liveIds,a.records graph tab]
  have old := (inventory raw).same (rinse_keys (vs:=us))
  exact (p.allocation old).same putPins_keys

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
