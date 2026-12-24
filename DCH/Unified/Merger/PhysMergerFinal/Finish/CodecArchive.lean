module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecJoin
import Mathlib.Tactic

/-! The in-place deep splice leaves every archive header, owner and bound cell intact. -/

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

theorem Inside.archive (inside : Inside root I J K G u b false p pkt h g x a lo hi) :
    ArchiveState x root h [] := by
  obtain ⟨_,_,_,_,_,_,post⟩ := inside.slab
  obtain ⟨base,outer,_,live,ov⟩ := post.full inside.complete
  obtain ⟨_,log,_⟩ := post.detached
  have body : Contents x base h := by
    intro i pos
    obtain ⟨inside,_,sites⟩ := content_off live.graph pos
    have off : i ≠ root := fun e => (List.nodup_cons.mp live.graph.unique).1
      (List.mem_append_right _ (e ▸ inside))
    exact (log.same i off sites).symm.trans (payload live.view ov log i pos)
  have prune : outside (archives x) [] = archives x := by
    funext d
    simp [Extract.outside,ArchivePath.prune,Extract.words]
  constructor
  · rw [prune]
    have old := of_log live .start
    have move {xs : List ℕ} {j : Fin 10} (p : Walk outer j xs) (lt : j.val < 6) : Walk h j xs := by
      apply p.move
      intro i _ row lk
      obtain ⟨q,rd,same⟩ := ov.read lk
      exact ⟨q,rd,same j lt⟩
    exact ⟨fun d => ⟨move (old.path d).1 (by decide),move (old.path d).2 (by decide)⟩,old.unique⟩
  · rw [prune]
    exact ⟨_,post.header,rfl,rfl⟩
  intro z m o own
  obtain ⟨⟨_,_,rd⟩,lk,_⟩ := liveOwner live m own
  have pos (i) (mi : i ∈ z.ids) : i ∈ x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,m,mi⟩
  obtain ⟨q,read,stop,fields⟩ := ninth live.graph ov (pos _ (by simp [SiteData.ids])) rd
  obtain ⟨w,ctrl,last,bits⟩ := ninth live.graph ov (pos _ (by simp [SiteData.ids,own])) lk
  refine ⟨own,(post.owner_box m own).empty,⟨_,read,stop,?_⟩,
    ⟨_,body.closed live.graph m,fun _ _ => rfl⟩,_,ctrl,last,bits⟩
  intro i l r
  rw [fields i (by omega)]
  fin_cases i <;> first | rfl | contradiction

include w
theorem Linked.off (mask : Compressed y (laneHeap a (tab a.pivot) h patch lo hi e) final)
    (mem : i ∈ h) (apart : i ∉ laneIds x) (idx : i ≠ (tab a.pivot).addr) :
    final.lookup i = h.lookup i := by
  obtain ⟨_,_,_,_,_,_,post⟩ := w.inside.slab
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have away (v) (m : v ∈ x.all) : Avoids i (pins v) :=
    ⟨fun eq => apart (eq ▸ loc_key m),fun eq => apart (eq ▸ node_key m)⟩
  have no : i ∉ patch := fun hit => w.fresh.1 _ hit mem
  have clear : ¬Deep y i := by
    rw [w.inside.buried.mask w.inside.layout w.inside.ends w.model w.inside.call.pivot.2.2.2]
    rintro (⟨hit,_⟩|hit)
    · exact apart (List.mem_append_left _ (List.mem_append_left _ hit.addr))
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
    exact no (w.join.patch.loc mv)
  have stay (v) (m : v ∈ remaining x a.pivot) := away _ (mem_remaining.mp m).1
  have ne : i ≠ a.pivot.addr ∧ i ≠ a.pivot.node := away _ mp
  rw [mask.keep clear,laneHeap,w.join.ends.away (stay _ w.join.left) (stay _ w.join.right)
    (fun _ m => avoid_live no (w.join.new_pins m)),Finmap.lookup_union_right no,
    stripped,Anchors.rest,Finmap.lookup_erase_ne ne.1,
    Finmap.lookup_erase_ne (show i ≠ a.pivot.cache from fun eq => apart (eq ▸ cache_key mp)),
    Finmap.lookup_erase_ne ne.2,Finmap.lookup_erase_ne idx]

theorem Linked.archive (mask : Compressed y (laneHeap a (tab a.pivot) h patch lo hi e) final) :
    ArchiveState x root final [] := by
  obtain ⟨_,_,live,_⟩ := w.graph
  obtain ⟨_,_,_,_,_,_,post⟩ := w.inside.slab
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  apply w.inside.archive.move live.graph
  intro i mi row rd
  have off : i ∉ laneIds x := by
    intro m
    have ne := archiveOff.old live.graph (List.mem_append_left _ m)
    exact mi.elim ne.1 ne.2
  have idx : i ≠ (tab a.pivot).addr := fun eq => index_off live.view mp
    (eq ▸ List.mem_cons.mpr (mi.imp_right (List.mem_append_right _)))
  exact ⟨_,(w.off mask (Finmap.mem_of_lookup_eq_some rd) off idx).trans rd,rfl,rfl,fun _ => rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
