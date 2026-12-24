module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecUnhook
public import DCH.Unified.Merger.SpineFront.PublishedLanes
import Mathlib.Tactic

/-! The logical splice preserves locator metadata and restores both doubly linked lists. -/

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
theorem Linked.metadata (m : v ∈ y.lane d) :
    LocatorData (laneHeap a (tab a.pivot) h patch lo hi e) d v := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  obtain ⟨_,_,_,_,_,_,post⟩ := w.inside.slab
  have join := w.join
  rcases w.parts m with ⟨m,ne⟩ | ⟨rfl,fresh⟩
  · have mv := inAll m
    have rem := mem_remaining.mpr ⟨mv,ne⟩
    have mem := join.old.stored.loc rem
    apply LocatorData.link _ join.ends (join.old.apart _ join.left _ rem).symm
      (fun _ n => (join.old_away mem n).2)
    have md : LocatorData h d v := by
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp m
      obtain ⟨side,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
      exact ⟨_,loc_read live ov mv (live.placed.loc _ (List.mem_toFinset.mpr mv) _ lk),
        rfl,congrArg TieBookWrapper.bit side,rfl,rfl⟩
    apply md.move
    simp only [stripped,Anchors.rest,Finmap.mem_erase] at mem
    rw [Finmap.lookup_union_right (fun hit => w.fresh.1 _ hit mem.2.2.2.2),
      stripped,Anchors.rest,Finmap.lookup_erase_ne mem.1,Finmap.lookup_erase_ne mem.2.1,
      Finmap.lookup_erase_ne mem.2.2.1,Finmap.lookup_erase_ne mem.2.2.2.1]
  obtain ⟨_,ready,_⟩ := w.packet
  have mem := ready.assets.loc fresh
  apply LocatorData.link _ join.ends (join.new_away mem join.left).2
    (fun u n => (ready.separate u n v fresh).symm)
  obtain ⟨_,lk,ptr,base,tag,node⟩ := ready.pointers.rows v fresh
  exact ⟨_,TieBookWrapper.leftRead lk,base,by rw [tag,w.inside.plan.side],node,ptr⟩

theorem Linked.links (d : Bool) :
    DLinks (laneHeap a (tab a.pivot) h patch lo hi e) ((y.lane d).map Loc.addr) := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  obtain ⟨pre,tail,span,now⟩ := w.model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  have other (ne : d ≠ b) : y.lane d = x.lane d := by
    rw [show d = !b by cases d <;> cases b <;> first | rfl | contradiction,w.model.other]
  obtain ⟨nd,path⟩ := old_links live.view ov d
  obtain ⟨_,ready,ends⟩ := w.packet
  have join := w.join
  have old (v) (m : v ∈ remaining x a.pivot) :
      (patch ∪ stripped a (tab a.pivot) h).lookup v.addr = h.lookup v.addr ∧ v.addr ∉ patch := by
    have mem := join.old.stored.loc m
    simp only [stripped,Anchors.rest,Finmap.mem_erase] at mem
    have off := fun hit => w.fresh.1 _ hit mem.2.2.2.2
    rw [Finmap.lookup_union_right off,stripped,Anchors.rest,Finmap.lookup_erase_ne mem.1,
      Finmap.lookup_erase_ne mem.2.1,Finmap.lookup_erase_ne mem.2.2.1,
      Finmap.lookup_erase_ne mem.2.2.2.1]
    exact ⟨rfl,off⟩
  by_cases ne : d = b
  · subst d
    have split : x.lane b = (pre ++ [lo]) ++ a.pivot :: hi :: tail := by simp [span]
    rw [split,List.map_append,List.map_append,List.map_singleton,List.map_cons,List.map_cons]
      at nd path
    rw [now,List.map_append,List.map_append,List.map_append,List.map_singleton,List.map_cons]
    unfold laneHeap
    apply path.replace nd
    · intro i m prev next c
      rw [←List.map_cons,←List.map_singleton,←List.map_append,←List.map_append] at m
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      have rem := outside_span live.graph span mv
      exact (c.move (old v rem).1).existing ends (old v rem).2
        (join.old.apart _ join.right _ rem).symm
    apply ready.pointers.links.patch ready.pointers.unique ends
    · intro i m j n
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp n
      exact (ready.separate _ mw _ mv).symm
    intro i m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    have mem := ready.assets.loc mv
    exact ⟨(join.new_away mem join.left).1,join.new_away mem join.right⟩
  rw [other ne]
  apply path.move
  intro i m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  have diff (w) (mw : w ∈ x.lane b) : v ≠ w := by
    rintro rfl;exact ne ((lane_side live.graph mv).symm.trans (lane_side live.graph mw))
  have rem := mem_remaining.mpr ⟨inAll mv,diff _ mp⟩
  have avoid (w) (mw : w ∈ x.lane b) : Avoids v.addr (pins w) :=
    ⟨((live.graph.separate (inAll mv) (inAll mw)).2 (diff _ mw)).1,
      (node_apart live.graph (inAll mv) (inAll mw)).1⟩
  rw [laneHeap,join.ends.away (avoid lo (by simp [span])) (avoid hi (by simp [span]))
    (fun _ n => join.old_away (join.old.stored.loc rem) n)]
  exact (old _ rem).1

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
