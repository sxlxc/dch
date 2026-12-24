module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBegin
import Mathlib.Tactic

/-! Recover the old node rows and the joined lanes across a deeply covered replacement. -/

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

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Crossing
variable {final done_ : Heap} {ws : Port → Word}
  (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)

include w
theorem Linked.oldTagged (d : Bool) : Tagged h (x.lane d) (x.jump d) := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.inside.slab
  exact (post.tagged d).move fun _ m => (post.keep _ (List.mem_append_left _
    (node_key (inAll m)))).symm

theorem Linked.remnant (live : LiveGraph x root base outer tab) (ov : SpineOverlay x outer h) :
    Remnant h (stripped a (tab a.pivot) h) (remaining x a.pivot) := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.inside.slab
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have inc (u) (mu : u ∈ x.all) {i} (mi : i ∈ laneIds x) : (tab u).addr ≠ i :=
    fun e => live.placed.fresh _ (List.mem_toFinset.mpr mu) (e.symm ▸ lane_base live.view mi)
  have lane {i} (m : i ∈ laneIds x) := (post.keep _ (List.mem_append_left _ m)).symm
  have same (i) (loc : i ≠ a.pivot.addr) (cache : i ≠ a.pivot.cache)
      (node : i ≠ a.pivot.node) (rec_ : i ≠ (tab a.pivot).addr) :
      (stripped a (tab a.pivot) h).lookup i = h.lookup i := by
    rw [stripped,Anchors.rest,Finmap.lookup_erase_ne loc,Finmap.lookup_erase_ne cache,
      Finmap.lookup_erase_ne node,Finmap.lookup_erase_ne rec_]
  have fresh {i} (m : i ∈ laneIds x) := (inc _ mp m).symm
  constructor
  · intro z m
    obtain ⟨mz,ne⟩ := mem_remaining.mp m
    obtain ⟨_,lk,ptr⟩ := (post.cache mz).2
    obtain ⟨⟨_,rd,key,cut⟩,record⟩ := post.indexed live.view ov mz
    have cut := cut.resolve_right (fun a => plain_tag live ov mz a.2.2.2)
    obtain ⟨addr,diff⟩ := live.graph.separate mz mp
    obtain ⟨n,c⟩ := node_apart live.graph mz mp
    have stable := (post.exterior.incident _ (index_off live.view mz)).symm
    refine ⟨⟨_,(same _ (live.graph.separate mp mz).1.symm (diff ne).2 c (fresh (cache_key mz))).trans
      ((lane (cache_key mz)).trans lk),ptr⟩,tab z,⟨⟨_,(same _ (diff ne).1 addr n
      (fresh (loc_key mz))).trans ((lane (loc_key mz)).trans rd),key,cut⟩,
      (same _ (inc _ mz (loc_key mp)) (inc _ mz (cache_key mp)) (inc _ mz (node_key mp))
        (mt (live.placed.inj _ (List.mem_toFinset.mpr mz) _ (List.mem_toFinset.mpr mp)) ne)).trans
          (stable.trans record)⟩,?_⟩
    intro t mt
    have sub := (mem_remaining.mp mt).1
    exact ⟨inc _ mz (loc_key sub),inc _ mz (node_key sub)⟩
  · intro z m
    obtain ⟨mz,ne⟩ := mem_remaining.mp m
    obtain ⟨la,ca⟩ := node_apart live.graph mp mz
    have rd := same z.node la.symm ca.symm (mt (nodeInj live.graph mz mp).mp ne)
      (fresh (node_key mz))
    refine ⟨?_,rd⟩
    rw [Finmap.mem_iff,rd]
    have mem : z.node ∈ h := (List.mem_append.mp mz).elim
      (fun m => (w.oldTagged false).mem m) (fun m => (w.oldTagged true).mem m)
    exact Finmap.mem_iff.mp mem
  exact fun _ m _ n => (node_apart live.graph (mem_remaining.mp n).1 (mem_remaining.mp m).1).1.symm

theorem Linked.join :
    Joined h (stripped a (tab a.pivot) h) patch (remaining x a.pivot) vs lo hi e := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  obtain ⟨_,_,_,_,_,_,post⟩ := w.inside.slab
  obtain ⟨_,_,span⟩ := post.near.span
  have sub := outside_span live.graph span
  obtain ⟨_,ready,ends⟩ := w.packet
  refine ⟨w.remnant live ov,ready.assets,ready.tagged,ready.separate,?_,
    sub (by simp),sub (by simp),caps ends⟩
  intro i n hit
  simp only [stripped,Anchors.rest,Finmap.mem_erase] at hit
  exact w.fresh.1 i n hit.2.2.2.2

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
