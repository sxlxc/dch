module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSuppliedDeck
import Mathlib.Tactic

/-! Reconstruct the physical cut and locator state from the unspaced representation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore SpineCore.Init Overlay
variable {J : Inputs} {G : Finset Point} {name : TieBookWrapper.Name} {tab : IncidentTable}
  {outer : Heap} {zz : SiteData}

namespace Supplied

theorem lanes (a : Supplied J G name root x h) (d : Bool) :
    SpineFront.FullLanes h d (x.lane d) := by
  obtain ⟨_,_,_,live,ov⟩ := a.graph
  constructor
  · have nd := (List.nodup_cons.mp live.graph.unique).2
    have all_ : (x.all.map Loc.addr).Nodup :=
      (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
        (List.nodup_append.mp nd).1).1).1).1
    rw [Data.all,List.map_append] at all_
    cases d
    · exact (List.nodup_append.mp all_).1
    exact (List.nodup_append.mp all_).2.1
  intro i hi
  have mv := mem_all (x:=x) (b:=d) (List.getElem_mem hi)
  obtain ⟨side,virt,_,_,_,_,rd⟩ := (live.graph.lanes d).cells _ hi
  have loc := Extract.loc_read live ov mv (live.placed.loc _ (List.mem_toFinset.mpr mv) _ rd)
  obtain ⟨r,lk,fields⟩ := ov.rows _ _ (live.placed.cache _ (List.mem_toFinset.mpr mv))
  refine ⟨side,virt,⟨_,loc,rfl,rfl,rfl,rfl,?_,rfl,rfl⟩,r,lk,?_,?_⟩
  · exact congrArg TieBookWrapper.bit side
  · intro j lt
    rw [(fields j).resolve_right (fun eq => lt.not_ge eq.1)]
    exact Function.update_of_ne (by omega) _ _
  exact (fields 6).resolve_right (by rintro ⟨_,bad,_⟩; contradiction)


theorem state (a : Supplied J G name root x h) : Chord.State x root h := by
  obtain ⟨base,outer,tab,live,ov⟩ := a.graph
  refine ⟨live.graph.unique,?_,fun b => ⟨_,a.top,by cases b <;> rfl⟩,a.lanes,?_,a.guard,?_⟩
  · intro i m
    rw [← Finmap.mem_keys,ov.keys,live.cover,List.mem_toFinset]
    exact List.mem_append_left _ m
  · intro d
    filter_upwards [a.logic.geometry] with τ input
    obtain ⟨pad,cert,_⟩ := input
    have chain := upperChain_increasing ((painted τ J G).side d).toFinset
    rw [←pad.legal.side_canonical,←(cert.directions d).source,List.pairwise_map] at chain
    exact chain
  intro b v mv i mark
  have mm := live.graph.shortcut v (mem_all mv) i mark
  rw [DisjointCoreFront.lane_side live.graph mv] at mm
  exact mm

theorem allowed (a : Supplied J G name root x h) : Fuse.Allowed x h := by
  obtain ⟨_,geo⟩ := a.geo.exists
  exact fun v m row rd => (geo.assigned v m row rd).imp_right And.left

end Supplied

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
