module
public import DCH.Unified.Merger.SpineFront.IndexedEdit
public import DCH.Unified.Merger.SpineFront.ViewJoined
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
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {base g dst : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}

include live
theorem index_off (m : v ∈ x.all) : (tab v).addr ∉ x.ids root := by
  rw [←List.mem_toFinset,←live.graph.cover,Finmap.mem_keys]
  exact live.placed.fresh _ (List.mem_toFinset.mpr m)

include post ov
theorem PostSlab.indexed (m : v ∈ x.all) : ViewIndex ext v (tab v) (MaskedAt x h v) := by
  obtain ⟨_,lk,_,key,cut⟩ := (viewed live ov m).1
  refine ⟨⟨_,(post.keep _ (List.mem_append_left _ (loc_key m))).trans lk,key,
    cut.imp_right (fun i => ⟨i.1,m,i.2,_,lk,i.1⟩)⟩,?_⟩
  have off := index_off live m
  rw [post.exterior.incident _ off]
  obtain ⟨_,rd,fields⟩ := ov.rows _ _ (live.placed.rows _ (List.mem_toFinset.mpr m))
  rw [rd];apply congrArg some;funext j
  rcases fields j with eq|⟨_,_,_,q,n,addr,_⟩
  · exact eq
  have area : q.addr ∈ Extract.area x := by
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
    rcases n with n|n|n|n|n|n <;> exact job_area _ _ n
  rw [addr] at area
  exfalso
  apply off;apply List.mem_cons_of_mem
  rcases List.mem_append.mp area with y|y
  · rcases List.mem_append.mp y with y|y
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ y)))
    exact List.mem_append_left _ (List.mem_append_right _ y)
  exact List.mem_append_right _ y

theorem PostSlab.remnant {idx : IncidentRec} {gone : Finset Cut}
    (step : DroppedCut root x b gone ext dst) (eq : idx.addr = (tab a.pivot).addr) :
    ViewRemnant ext (stripped a idx dst) (remaining x a.pivot) (MaskedAt x h) := by
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have inc (u) (mu : u ∈ x.all) {i} (mi : i ∈ laneIds x) : (tab u).addr ≠ i :=
    fun e => live.placed.fresh _ (List.mem_toFinset.mpr mu) (e.symm ▸ lane_base live mi)
  have lane {i} (m : i ∈ laneIds x) : dst.lookup i = ext.lookup i :=
    (post.lane_read live step m).trans (post.keep _ (List.mem_append_left _ m)).symm
  have same (i) (loc : i ≠ a.pivot.addr) (cache : i ≠ a.pivot.cache)
      (node : i ≠ a.pivot.node) (rec_ : i ≠ (tab a.pivot).addr) :
      (stripped a idx dst).lookup i = dst.lookup i := by
    rw [stripped,Anchors.rest,eq,Finmap.lookup_erase_ne loc,Finmap.lookup_erase_ne cache,
      Finmap.lookup_erase_ne node,Finmap.lookup_erase_ne rec_]
  have fresh {i} (m : i ∈ laneIds x) := (inc _ mp m).symm
  constructor
  · intro z m
    obtain ⟨mz,ne⟩ := mem_remaining.mp m
    obtain ⟨_,lk,ptr⟩ := (post.cache mz).2
    obtain ⟨⟨_,rd,key,cut⟩,record⟩ := post.indexed live ov mz
    obtain ⟨addr,diff⟩ := live.graph.separate mz mp
    obtain ⟨n,c⟩ := node_apart live.graph mz mp
    have off := index_off live mz
    have stable : dst.lookup (tab z).addr = ext.lookup (tab z).addr := step.same
      (fun e => off (List.mem_cons.mpr (.inl e))) (fun q => off
        (.tail _ (List.mem_append_left _ (List.mem_append_right _ q))))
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
    have rd := (same z.node la.symm ca.symm (mt (nodeInj live.graph mz mp).mp ne)
      (fresh (node_key mz))).trans (lane (node_key mz))
    refine ⟨?_,rd⟩
    rw [Finmap.mem_iff,rd]
    have mem : z.node ∈ ext := (List.mem_append.mp mz).elim
      (fun m => (post.tagged false).mem m) (fun m => (post.tagged true).mem m)
    exact Finmap.mem_iff.mp mem
  exact fun _ m _ n => (node_apart live.graph (mem_remaining.mp n).1 (mem_remaining.mp m).1).1.symm

end DCH.Unified.Merger.SpineFront
