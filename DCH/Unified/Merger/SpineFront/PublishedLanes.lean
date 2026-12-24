module
public import DCH.Unified.Merger.SpineFront.PostFront
public import DCH.Unified.Merger.SpineFront.FinalPayload
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing Sweep CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : FrontMem}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : Edited root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)

theorem LaneRows.assemble {dst : Heap} {d} {j} (tag : Tagged ext vs j)
    (links : DLinks dst (vs.map Loc.addr))
    {P : Loc → Prop} (live : ∀ v ∈ vs, ViewLive ext v (P v))
    (mask : ∀ v : Loc, v.side = d → P v → Sheltered vs v) (nodes : ∀ v ∈ vs, LocatorData ext d v)
    (rows : ∀ v ∈ vs, LaneEntry dst ext d v) : LaneRows ext d vs := by
  constructor
  · apply tag.nd.of_map.map_on
    intro v mv w mw eq
    obtain ⟨_,lk,_,_,a,_⟩ := nodes _ mv
    obtain ⟨_,rd,_,_,b,_⟩ := nodes _ mw
    change v.addr = w.addr at eq
    rw [eq] at lk
    cases Option.some.inj (lk.symm.trans rd)
    exact List.inj_on_of_nodup_map tag.nd mv mw (Word.ptr.inj (a.symm.trans b))
  intro i hi
  have m := List.getElem_mem (l:=vs) hi
  obtain ⟨⟨side,virt,_,cache,fields⟩,same⟩ := rows _ m
  obtain ⟨_,rd,base,direction,node,key⟩ := nodes _ m
  obtain ⟨⟨_,cl,ptr⟩,_,⟨_,lk,_,cut⟩,_⟩ := live _ m
  obtain ⟨_,read,n,p⟩ := (links.atIndex i hi).move same
  cases Option.some.inj (read.symm.trans rd)
  cases Option.some.inj (lk.symm.trans rd)
  cases Option.some.inj (cl.symm.trans cache)
  exact ⟨side,virt,⟨_,rd,base,n,key,p,direction,node,cut.imp_right (And.imp id (mask _ side))⟩,_,cache,fields,ptr⟩

include out
theorem Edited.lanes (edit : PerturbedEdit I K b p xs J G flip) (d : Bool) {j}
    (tag : Tagged ext (data.lane d) j) : LaneRows ext d (data.lane d) := by
  obtain ⟨_,_,_,_,_,_,live,ov,guard,_,log⟩ := out.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  refine LaneRows.assemble tag (post.current_links change live ov edit guard.model d)
    (out.live d) (fun _ => post.sheltered guard.model) (out.nodes edit d) ?_
  obtain ⟨pre,tail,span,now⟩ := guard.model.span
  intro v mv
  by_cases e : d = b
  · subst d
    by_cases fresh : v ∈ vs
    · have off := guard.locations edit mv
      exact post.fresh_entry change live ov log edit ⟨off.1,off.2.1⟩ fresh
    have rem : v ∈ (pre ++ [lo]) ++ hi :: tail := by simp [now] at mv;simp;tauto
    apply post.old_entry change live ov log edit _ (mem_remaining.mp
      (outside_span live.graph span rem)).2
    simp at rem; simp [span]; tauto
  have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [other,guard.model.other,←other] at mv
  apply post.old_entry change live ov log edit mv
  rintro rfl
  exact e ((lane_side live.graph mv).symm.trans (lane_side live.graph (b:=b) (by simp [span])))

end DCH.Unified.Merger.SpineFront
