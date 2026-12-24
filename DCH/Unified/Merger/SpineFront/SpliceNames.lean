module
public import DCH.Unified.Merger.SpineFront.SplicePacket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b false p xs h f s owned ext x a lo hi rows l r)

variable {dst patch : Heap} {idx : IncidentRec} {gone : Finset Cut}
  {m : Full} {vs : List Loc} {e : Option Endpoints}

include post
theorem PostSlab.splice_names (edit : PerturbedEdit I K b p xs J G false)
    (step : DroppedCut root x b gone ext dst) (cells : PivotCells a idx dst)
    (ready : PacketReady x a lo hi xs patch vs m) :
    LaneNames I J G b false p xs u (patchName I u false vs) x a lo hi
      (linked (patch ∪ stripped a idx dst) (pins lo) (pins hi) e) := by
  obtain ⟨_,_,tab,live,ov⟩ := post.input
  have plan := post.plan edit
  obtain ⟨l,r,span,cur⟩ := plan.current
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  obtain ⟨_,rd,_,_,tag⟩ := cells.loc
  obtain ⟨_,lk,_,_,ptr⟩ := (post.pivot_cells live ov step).loc
  have eq : idx.addr = (tab a.pivot).addr :=
    Word.ptr.inj (tag.symm.trans ((congrFun (Option.some.inj (rd.symm.trans lk)) 6).trans ptr))
  have pts := ready.points
  rw [plan.side] at pts
  refine ⟨?_,by simp,plan.other,l,r,vs,span,pts,?_,cur _ pts,?_,by simp⟩
  · intro q mq ne
    obtain ⟨d,md,pt,addr⟩ := post.logical.names q mq
    have diff : d ≠ a.pivot := by
      intro hit;rw [hit,post.point edit] at pt;exact ne (congrArg TaggedPoint.pt pt.symm)
    have mem := (post.survives live ov step mp (inAll md) diff).1
    have same : patchName I u false vs q = u q := by simp [patchName,mq]
    refine ⟨same,?_⟩
    rw [same,←addr,←Finmap.mem_keys,linked_keys,Finmap.mem_keys,stripped,eq]
    exact Finmap.mem_union.mpr (.inr mem)
  · intro d md
    rw [←Finmap.mem_keys,linked_keys,Finmap.mem_keys]
    exact Finmap.mem_union.mpr (.inl (ready.assets.loc md))
  intro q mq fresh
  have hit : real ∅ b q ∈ vs.map Loc.point := by
    rw [pts];exact List.mem_map_of_mem mq
  obtain ⟨v,mv,pt⟩ := List.mem_map.mp hit
  have m : ∃ v ∈ vs, v.point.pt = q := ⟨v,mv,by rw [pt];rfl⟩
  exact ⟨m.choose,m.choose_spec.1,m.choose_spec.2,by simp [patchName,fresh,m]⟩

end DCH.Unified.Merger.SpineFront
