module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Restore
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}

open CutList
variable {h g base : Heap} {ds : List Signal} {ys : List SiteData} {z : SiteData}


variable {v : State}
structure Output (τ : Params) (base : Heap) (tab : CandidateTable S)
    (j : Refine.Job S T H) (t : State) (ys : List SiteData) : Prop where
  stored : Region t.heap base (ys.flatMap SiteData.ids)
  clean : ∀ z ∈ ys, Clean t.heap z
  order : StackRows t.heap ys.reverse
  head : saved t (arg 3) = stackHead ys.reverse .nil
  zero : saved t (arg 9) = .nil
  archive : ∃ cells : HeldSites tab j.a j.d, aligned τ cells ys ∧
    SiteBand.Tiling (discretize T H) j.a.point.1 j.d.point.1 (cellBands cells)

theorem flushed (forest : Start.Decode.Forest τ W [j] os rs)
    (above : Above (discretize T H) j) (frame : CandidateFrame tab j.a.point j.d.point j.state.rows)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (len : os.length = 2*decisions rs+1) (park : os.filterMap Op.parked = zs)
    (live : Region v.heap base (os.filterMap Op.spare ++ zs.flatMap SiteData.ids))
    (kept : ∀ z ∈ zs, Clean v.heap z) (read : Reads v.heap .nil os)
    (head : saved v (arg 3) = top os .nil) (zero : saved v (arg 9) = .nil)
    (nd : (os.map Op.addr).Nodup) :
    ∃ t ys, Start.Decode.program.Runs v t (52*os.length+5) v.size ∧
      Output τ base tab j t ys ∧ ys.Perm zs := by
  have trace : Traced τ W [.stationary j 0] rs (os.map Signal.turn) := by
    simpa only [List.append_nil,List.nil_append] using
      (Traced.scan (m:=0) forest len .nil)
  have distinct : (Start.Decode.names (os.map Signal.turn)).Nodup := by
    rw [Start.Decode.names,List.map_map]
    exact nd
  obtain ⟨t,ds,go,tape,regs,order,perm,away,keys⟩ := program_runs trace read.tape
    (by rw [start_turn,head]) zero distinct
  rw [cost_eq,List.length_map] at go
  obtain ⟨hd,st,cert⟩ := from_output order above frame model tape
  let xs := ds.filterMap Signal.parked
  have p : xs.Perm zs := (parked_perm perm).trans (by rw [park])
  have pr : xs.reverse.Perm zs := (List.reverse_perm _).trans p
  have acc := accurate forest above park
  have spare : (os.map Signal.turn).filterMap Signal.spare = os.filterMap Op.spare := by
    rw [List.filterMap_map]
    rfl
  rw [spare] at keys
  refine ⟨t,xs.reverse,go,⟨(region_after live acc away keys).perm (pr.symm.flatMap_right _),
      ?_,?_,?_,?_,cert⟩,pr⟩
  · intro z m
    have mz := pr.mem_iff.mp m
    exact restored live acc away mz (kept z mz) (new_header st (List.mem_reverse.mp m))
  · rw [List.reverse_reverse];exact st
  · rw [List.reverse_reverse,regs,Function.update_self,hd]
  rw [regs,Function.update_of_ne (show arg 9 ≠ arg 3 by decide),zero]

end DCH.Unified.Merger.PhysMergerFinal.Border
