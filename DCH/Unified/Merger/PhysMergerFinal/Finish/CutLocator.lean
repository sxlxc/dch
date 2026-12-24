module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPair
import Mathlib.Tactic

/-! A preparation trims exactly one lane successor. In particular it
keeps every locator backlink, owner tag, and point cache available to
the subsequent bridge searches. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}

open Start DisjointCoreBack DisjointCoreCreate RenewPrep MergerBands SymbolicCreate
variable {src out : Memory} {job : Work root I J K G u b flip p xs h f src out}
  {pre tail : List Loc} {left right : List Cut} {w : Renew.Window}

open TieBookWrapper (Mem)
open BackChain

variable {low_ : Choice job false} {high_ : Choice job true}

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {west : low_.Input} {east : high_.Input} {m : Mem}
  {sd : Bool} {z' : Choice job d} {j : Fin 10}

theorem prep_keep (a : Preparation j d m) (off : i ∉ a.cs.flatMap Cut.ids) :
    Fields m.heap a.output.heap i (fun j => j ≠ 1) := by
  intro r rd
  obtain ⟨_,part⟩ := a.heap_split
  have miss : i ∉ a.retired := by
    rwa [←Finmap.mem_keys,a.input.owned.keys,List.mem_toFinset]
  rw [a.input.initial.eq,Finmap.lookup_union_right miss] at rd
  obtain ⟨row,lk,eq⟩ := read_update rd (laneTail a.vs) 1 .nil
  have inside : (detached a.retired a.cs ∪ trimmed a.base a.vs).lookup i = some row := by
    have free : i ∉ detached a.retired a.cs := by
      rwa [←Finmap.mem_keys,detached,updField_keys,updField_keys,Finmap.mem_keys]
    exact (Finmap.lookup_union_right free).trans lk
  refine ⟨row,?_,fun j ne => by simp [eq,ne]⟩
  rw [part.eq,Finmap.lookup_union_right (fun hit =>
    part.sep _ hit (Finmap.mem_of_lookup_eq_some inside))]
  exact inside

theorem side_of_all (mv : v ∈ job.data.all) : ∃ sd, v ∈ job.data.lane sd := by
  rcases List.mem_append.mp mv with m|m
  · exact ⟨false,m⟩
  exact ⟨true,m⟩

theorem Pair.locator (a : Pair west east m) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ job.data.all) :
    Fields m.heap a.r.output.heap v.addr (fun j => j ≠ 1) := by
  obtain ⟨sd,n⟩ := side_of_all mv
  apply (prep_keep a.l ?_).trans (prep_keep a.r ?_)
  · rw [a.left.retired]
    exact (locator_off (surviving_shadow actual edit _) n low_.inc).1
  rw [a.right.retired]
  exact (locator_off (surviving_shadow actual edit _) n high_.inc).1

theorem Choice.Fits.off_cache {input : z'.Input} {l : Preparation (cutHeadField d) d m}
    (a : Choice.Fits input l) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ job.data.all) :
    v.cache ∉ l.writeRows := by
  obtain ⟨sd,n⟩ := side_of_all mv
  have off := (locator_off (surviving_shadow actual edit _) n z'.inc).2
  have not_cut : v.cache ∉ z'.cs.map Cut.addr := fun hit => off ((Cut.addr_sub _).subset hit)
  intro hit
  simp only [Preparation.writeRows,a.retired,a.vertices,laneTail,List.mem_toFinset,
    List.mem_append,Option.mem_toList] at hit
  rcases hit with (e|e)|e
  · exact not_cut (List.mem_of_head? e)
  · exact not_cut (List.mem_of_getLast? e)
  obtain ⟨q,mq,eq⟩ := List.mem_map.mp (List.mem_of_getLast? e)
  exact cache_ne job n ((sub_lane z'.span).subset mq) eq.symm

theorem Pair.cache (a : Pair west east m) (actual : Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ job.data.all) (live : v.cache ∈ m.heap) :
    a.r.output.heap.lookup v.cache = m.heap.lookup v.cache := by
  exact a.read_at_end (X:={v.cache}) (Finset.singleton_subset_iff.mpr (Finmap.mem_keys.mpr live))
    (Finset.disjoint_singleton_left.mpr (a.left.off_cache actual edit mv))
    (Finset.disjoint_singleton_left.mpr (a.right.off_cache actual edit mv)) _ (by simp)

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
