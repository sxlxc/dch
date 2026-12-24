module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecArchive
import Mathlib.Tactic

/-! Reach every surviving incident slot and every search node through the compressed splice. -/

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
theorem Linked.node (mv : v ∈ remaining x a.pivot ∨ v ∈ vs) :
    ¬Deep y v.node ∧ ∀ u ∈ x.all, v.node ≠ (tab u).addr := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  have mem : ∀ i ∈ laneIds x, i ∈ h := by
    intro i m
    rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
    exact live.placed.old (lane_base live.view m)
  have addr : v.node ∉ x.all.map Loc.addr := by
    intro hit
    obtain ⟨q,mq,eq⟩ := List.mem_map.mp hit
    rcases mv with m|m
    · exact (node_apart live.graph mq (mem_remaining.mp m).1).1 eq
    exact w.fresh.1 _ (w.join.path.mem m) (eq ▸ mem _ (loc_key mq))
  have fresh : v.node ∉ vs.map Loc.addr := by
    intro hit
    obtain ⟨q,mq,eq⟩ := List.mem_map.mp hit
    rcases mv with m|m
    · exact w.fresh.1 _ (w.join.patch.loc mq)
        (eq.symm ▸ mem _ (node_key (mem_remaining.mp m).1))
    exact w.join.sep v m q mq eq.symm
  refine ⟨?_,?_⟩
  · rw [w.inside.buried.mask w.inside.layout w.inside.ends w.model w.inside.call.pivot.2.2.2]
    exact fun n => addr (n.resolve_right fresh).1.addr
  intro u mu eq
  rcases mv with m|m
  · exact live.placed.fresh _ (List.mem_toFinset.mpr mu)
      (eq ▸ lane_base live.view (node_key (mem_remaining.mp m).1))
  have present : (tab u).addr ∈ h := by
    rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
    exact Finmap.mem_of_lookup_eq_some (live.placed.rows _ (List.mem_toFinset.mpr mu))
  exact w.fresh.1 _ (w.join.path.mem m) (eq.symm ▸ present)

theorem Linked.via (mask : Compressed y (laneHeap a (tab a.pivot) h patch lo hi e) final) :
    Routes x a.pivot false tab final := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  obtain ⟨_,_,_,_,_,_,post⟩ := w.inside.slab
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  intro v mv alive
  have ne : v ≠ a.pivot := fun eq => (alive.resolve_left (by decide)) (congrArg Loc.node eq)
  have stay := mem_remaining.mpr (show v ∈ x.all ∧ v ≠ a.pivot from ⟨mv,ne⟩)
  let sub := stripped a (tab a.pivot) h
  have carry (i) (mi : i ∈ sub) : (patch ∪ sub).lookup i = h.lookup i := by
    rw [Finmap.lookup_union_right (fun n => w.join.dis _ n mi)]
    simp only [sub,stripped,Anchors.rest,Finmap.mem_erase] at mi
    unfold sub
    rw [stripped,Anchors.rest,
      Finmap.lookup_erase_ne mi.1,Finmap.lookup_erase_ne mi.2.1,Finmap.lookup_erase_ne mi.2.2.1,
      Finmap.lookup_erase_ne mi.2.2.2.1]
  have path : Via (patch ∪ sub) v (tab v).addr := by
    obtain ⟨_,lk,ptr⟩ := post.node_seven mv
    obtain ⟨_,rd,_,idx,_⟩ := (vertex live ov mv).loc
    have record : (tab v).addr ∈ h := by
      rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
      exact Finmap.mem_of_lookup_eq_some (live.placed.rows _ (List.mem_toFinset.mpr mv))
    refine ⟨⟨_,(carry _ (w.join.old.nodes _ stay).1).trans
      ((post.keep _ (List.mem_append_left _ (node_key mv))).symm.trans lk),ptr⟩,
      ⟨_,(carry _ (w.join.old.stored.loc stay)).trans rd,idx⟩,Finmap.mem_union.mpr (.inr ?_)⟩
    have inc {i} (m : i ∈ laneIds x) : (tab v).addr ≠ i := fun eq =>
      live.placed.fresh _ (List.mem_toFinset.mpr mv) (eq.symm ▸ lane_base live.view m)
    simp only [sub,stripped,Anchors.rest,Finmap.mem_erase]
    exact ⟨inc (loc_key mp),inc (cache_key mp),inc (node_key mp),
      mt (live.placed.inj _ (List.mem_toFinset.mpr mv) _ (List.mem_toFinset.mpr mp)) ne,record⟩
  have stable : Via (laneHeap a (tab a.pivot) h patch lo hi e) v (tab v).addr :=
    path.move stable_link
  obtain ⟨⟨_,lk,tag⟩,⟨_,rd,idx⟩,mem⟩ := stable
  exact ⟨⟨_,(mask.keep (w.node (.inl stay)).1).trans lk,tag⟩,
    ⟨_,mask.read rd,(compress_other (by decide)).trans idx⟩,mask.mem.mpr mem⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
