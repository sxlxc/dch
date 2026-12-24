module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecNewRows
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCandidate
import Mathlib.Tactic

/-! The old and fresh allocation tables concatenate after removing the pivot and its three companion cells. -/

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


open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}


def mix (vs : List Loc) (tab table : IncidentTable) : IncidentTable :=
  fun v => if v ∈ vs then table v else tab v

def removed (v : Loc) (tab : IncidentTable) :=
  [v.addr,v.cache,v.node,(tab v).addr]

theorem live_nodup (live : LiveGraph x root base outer tab) : (x.liveIds root tab).Nodup := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).1).1).1).1
  rw [Data.liveIds,List.nodup_append]
  refine ⟨live.graph.unique,nd.of_map.map_on ?_,?_⟩
  · exact fun _ m _ n => live.placed.inj _ (List.mem_toFinset.mpr m) _ (List.mem_toFinset.mpr n)
  intro i m j n
  obtain ⟨_,n',rfl⟩ := List.mem_map.mp n
  exact fun e => index_off live.view n' (e ▸ m)

theorem revise_ids (l r : Option Refit) (z : SiteData) :
    (revise l r z).ids = z.ids := by
  simp [SiteData.ids,revise,Function.comp_def,reowner_addr]

theorem both_ids (l r : Option Refit) (stream : List Loc) :
    (candidate x y l r stream).both.flatMap SiteData.ids = x.both.flatMap SiteData.ids := by
  have both : (candidate x y l r stream).both = x.both.map (revise l r) := by
    rw [Data.both,Data.both,List.map_append]
    rfl
  simp [both,List.flatMap_map,revise_ids]

variable (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)
include w

theorem Linked.whole_span : ∃ l r : List Loc,
    x.all = l ++ [a.pivot] ++ r ∧ y.all = l ++ vs ++ r := by
  obtain ⟨pre,tail,prior,next⟩ := w.model.span
  have other := w.model.other
  unfold Data.all
  cases b
  · exact ⟨pre++[lo],(hi::tail)++x.lane true,by simp [prior],by simp [next,
      show y.lane true = x.lane true from other]⟩
  exact ⟨x.lane false++pre++[lo],hi::tail,by simp [prior],by simp [next,
    show y.lane false = x.lane false from other]⟩

theorem Linked.apart (m : v ∈ x.all) : v ∉ vs := by
  obtain ⟨_,_,live,ov⟩ := w.graph
  intro new_
  refine w.fresh.1 _ (w.join.patch.loc new_) ?_
  rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
  exact live.placed.old (lane_base live.view (loc_key m))

theorem Linked.all_ids (l r : Option Refit) (stream : List Loc) (table : IncidentTable) :
    ((candidate x y l r stream).liveIds root (mix vs tab table) ++ removed a.pivot tab).Perm
      (x.liveIds root tab ++ blocks vs table) := by
  obtain ⟨xs,ys,before,after⟩ := w.whole_span
  have kept (zs : List Loc) (sub : zs ⊆ x.all) :
      zs.map (fun v => (mix vs tab table v).addr) = zs.map (fun v => (tab v).addr) :=
    List.map_congr_left fun _ m => by simp [mix,w.apart (sub m)]
  have fresh : vs.map (fun v => (mix vs tab table v).addr) = vs.map (fun v => (table v).addr) :=
    List.map_congr_left fun _ m => by simp [mix,m]
  have sub : xs ⊆ x.all := by
    rw [before]
    exact fun _ m => List.mem_append_left _ (List.mem_append_left _ m)
  have sub' : ys ⊆ x.all := by rw [before];exact List.subset_append_right _ _
  rw [Data.liveIds,Data.liveIds,Data.ids,Data.ids,both_ids]
  have same : (candidate x y l r stream).all = y.all := rfl
  have cuts : (candidate x y l r stream).cuts = x.cuts := w.cuts
  rw [same,cuts,before,after]
  simp only [List.map_append,kept xs sub,kept ys sub',fresh,blocks]
  apply List.perm_iff_count.mpr
  intro i
  simp only [List.count_append,List.count_cons,List.map_cons,List.map_nil,removed,List.count_nil]
  omega

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
