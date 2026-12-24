module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSites
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneTagged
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

open Block.Body (node_free read_cache)
open DisjointCoreCreate.Relabel (loc)
open TaggedBridgeSearch

theorem AdjacentRun.Processed.nodeRows
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (sub : us ⊆ x.lane d) (m : i ∈ x.all.map Loc.node) (lk : base.lookup i = some row) :
    (GraphRows.body dst (repinned job us g)).lookup i = some row := by
  have nd := live.graph.unique
  have nd₀ := (List.nodup_cons.mp nd).2
  have key : i ∈ locKeys x := List.mem_append_right _ m
  obtain ⟨off,free⟩ := node_free nd₀ m
  have away : i ∉ x.all.map Loc.cache := fun n =>
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp nd₀).1).1).2.2 _
      (List.mem_append_right _ n) _ m rfl
  have old := live.placed.keep _ (Finmap.mem_of_lookup_eq_some lk) (by
    intro v mv
    have z := List.mem_toFinset.mp mv
    exact ⟨fun e => off (e.symm ▸ List.mem_map_of_mem z),
      fun e => away (e.symm ▸ List.mem_map_of_mem z)⟩)
  obtain ⟨r,rd,eq⟩ := Codec.prior_read live ov (old.trans lk)
  rw [rewind_off free] at eq
  subst r
  have same : (repinned job us g).lookup i = some row := by
    apply column_eq rd
    intro j
    apply p.column
    · exact ⟨awayCuts nd key,fun e => ((List.nodup_cons.mp nd).1 (e ▸ locBody key)).elim,
        fun n => (off (List.map_subset _ (subAll sub) n)).elim⟩
    exact fun n => (away (List.map_subset _ (subAll sub) n)).elim
  have m' : i ∈ dst.all.map Loc.node := by rw [a.all,List.map_map];exact m
  obtain ⟨neg,out⟩ := node_free (List.nodup_cons.mp p.state.unique).2 m'
  have val : i ∈ dst.bodyIds := locBody (List.mem_append_right _ m')
  rw [GraphRows.body,mapped_read _ val same,GraphRows.stripped,ite_eq_right neg,rewind_off out]

theorem AdjacentRun.Processed.tagged
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (sub : us ⊆ x.lane d) (b : Bool) :
    DisjointCoreFront.Index dst b (dst.jump b) (GraphRows.body dst (repinned job us g)) := by
  have rows : DisjointCoreFront.Index dst b (dst.jump b) base := by
    unfold DisjointCoreFront.Index DisjointCoreFront.addr DisjointCoreFront.nodes
      DisjointCoreFront.tags DisjointCoreFront.path
    rw [a.jump,a.lane,List.map_map,List.map_map,List.map_map]
    exact (live.graph.lanes b).tagged
  refine ⟨rows.toLayout,?_⟩
  intro n hn
  have mem : addr dst b n ∈ dst.all.map Loc.node := by
    obtain ⟨v,mv,e⟩ := List.mem_map.mp (node_mem (x:=dst) (b:=b) hn)
    exact List.mem_map.mpr ⟨v,mem_all mv,e⟩
  apply p.nodeRows a live ov sub _ (rows.nodeRow n hn)
  rw [a.all,List.map_map] at mem
  exact mem

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
