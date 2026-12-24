module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCovered
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseResetColumns
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

open SpineCore.Init Overlay Extract
variable {J A : Inputs} {K : Finset Point} {name : Name} {τ : Params}
  {C D : SpineCore.Columns}

theorem AdjacentRun.Processed.ownerLinks
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (nd : (x.ids root).Nodup) (sub : us ⊆ x.lane d)
    (old : OwnerLinks τ A x h C) (cols : SameColumns a C D) :
    OwnerLinks τ A dst (repinned job us g) D := by
  intro z mz o eq
  rw [a.both] at mz
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mz
  obtain ⟨w,mw,rfl⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨e,l,r,bet,ls,rs,seq,west,east,q,lk,left,right⟩ := old s ms w mw
  refine ⟨e,l,r,bet,ls.map (Incident.site a.tags),rs.map (Incident.site a.tags),
    by rw [a.spine,seq,List.map_append],?_,?_,q,?_,?_,?_⟩
  · intro y my
    rw [List.getLast?_map] at my
    obtain ⟨u,mu,rfl⟩ := Option.map_eq_some_iff.mp my
    obtain ⟨n,k,hx⟩ := west u mu
    have m : u ∈ spine x := by rw [seq]; exact List.mem_append_left _ (List.mem_of_getLast? mu)
    rw [a.plain]
    exact ⟨List.mem_map_of_mem n,k,(cols _ m).2.trans hx⟩
  · intro y my
    rw [List.head?_map] at my
    obtain ⟨u,mu,rfl⟩ := Option.map_eq_some_iff.mp my
    obtain ⟨n,k,hx⟩ := east u mu
    have m : u ∈ spine x := by rw [seq]; exact List.mem_append_right _ (List.mem_of_head? mu)
    rw [a.plain]
    exact ⟨List.mem_map_of_mem n,k,(cols _ m).1.trans hx⟩
  · have n : w.addr ∈ siteKeys x :=
      List.mem_flatMap.mpr ⟨s,ms,by simp [SiteData.ids,mw]⟩
    exact p.siteSame nd sub n lk
  · rw [List.getLast?_map,Option.map_map];exact left
  rw [List.head?_map,Option.map_map];exact right

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
