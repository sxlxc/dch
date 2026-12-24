module
public import DCH.Unified.Merger.DisjointCoreWindow.TaggedReplace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath Scrubbing
open DCH.JoinDelete.Physical (Directory)
namespace TaggedLane

def remaining (x : Data) (p : Loc) := x.all.filter fun v => decide (v ≠ p)

structure Remnant (w h : Heap) (xs : List Loc) : Prop where
  stored : Assets h xs
  nodes : ∀ v ∈ xs, v.node ∈ h ∧ h.lookup v.node = w.lookup v.node
  apart : ∀ v ∈ xs, ∀ z ∈ xs, v.node ≠ z.addr

variable {D : Directory} {r cost : ℕ} {I : Inputs} {K : Finset Point} {u : Name}
  {b : Bool} {p : Point} {h f w saved : Heap} {s v : Store R_win 10} {tab : IncidentTable}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem mem_remaining {u p : Loc} :
    u ∈ remaining x p ↔ u ∈ x.all ∧ u ≠ p := by simp [remaining]

theorem remnant (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab) :
    Remnant w (stripped a (scrubIncident v (tab a.pivot)) w) (remaining x a.pivot) := by
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  have mp := inAll (anchor_lane ready.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  obtain ⟨old,_,_,_,_,_,_,live,log,_⟩ := st.history
  have graph := live.graph
  obtain ⟨chains,_,rows⟩ := old_rows st
  have inc (u) (mu : u ∈ x.all) : OutsideLane x (tab u).addr :=
    (tag_index_off live log ((tag_incident live log mu).trans_ne (by simp))).1
  have same (i) (loc : i ≠ a.pivot.addr) (cache : i ≠ a.pivot.cache)
      (node : i ≠ a.pivot.node) (rec_ : i ≠ (tab a.pivot).addr) :
      (stripped a (scrubIncident v (tab a.pivot)) w).lookup i = w.lookup i := by
    change (stripped a (tab a.pivot) w).lookup i = _
    rw [stripped,Anchors.rest,Finmap.lookup_erase_ne loc,Finmap.lookup_erase_ne cache,
      Finmap.lookup_erase_ne node,Finmap.lookup_erase_ne rec_]
  have fresh {i} (m : i ∈ laneIds x) : i ≠ (tab a.pivot).addr :=
    fun e => inc _ mp (e ▸ m)
  constructor
  · intro z m
    obtain ⟨mz,ne⟩ := mem_remaining.mp m
    obtain ⟨⟨_,lk,ptr⟩,⟨_,rd,key,cut⟩,record⟩ := rows _ mz
    obtain ⟨addr,diff⟩ := graph.separate mz mp
    obtain ⟨n,c⟩ := node_apart graph mz mp
    have off {i} (m : i ∈ laneIds x) : (tab z).addr ≠ i := fun e => inc _ mz (e.symm ▸ m)
    refine ⟨⟨_,(same _ (graph.separate mp mz).1.symm (diff ne).2 c (fresh (cache_key mz))).trans lk,
      ptr⟩,scrubIncident v (tab z),⟨⟨_,(same _ (diff ne).1 addr n (fresh (loc_key mz))).trans rd,
        key,cut⟩,(same _ (off (loc_key mp)) (off (cache_key mp)) (off (node_key mp))
          (tag_incident_inj live log mz mp ne)).trans record⟩,?_⟩
    intro t mt
    have sub := (mem_remaining.mp mt).1
    exact ⟨off (loc_key sub),off (node_key sub)⟩
  · intro z m
    obtain ⟨mz,ne⟩ := mem_remaining.mp m
    obtain ⟨la,ca⟩ := node_apart graph mp mz
    have eq := same z.node la.symm ca.symm (mt (nodeInj graph mz mp).mp ne) (fresh (node_key mz))
    refine ⟨?_,eq⟩
    rw [Finmap.mem_iff,eq]
    have m : z.node ∈ w := (List.mem_append.mp mz).elim (fun m => (chains false).mem m)
      (fun m => (chains true).mem m)
    exact Finmap.mem_iff.mp m
  exact fun _ m _ n => (node_apart graph (mem_remaining.mp n).1 (mem_remaining.mp m).1).1.symm

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
