module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecIncoming
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Service
public import DCH.Unified.Merger.PhysMergerFinal.Selective.ViewRefresh
import Mathlib.Tactic

/-! Lift a canonical incoming window to its physical view and recover a canonical overlay after the selective passes. -/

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

open SpineCore.Extract
variable {D : ℕ → Prop} {base outer logical actual : Heap} {tab : IncidentTable}

open SpineBack SpineCore.Init ArchivePath
variable {w : SpineBack.Window}

theorem projected_refresh (live : LiveGraph x root base outer tab)
    (logic : Logical x I K u)
    (a : Repair.Prepared x tab w I K root outer h)
    (sp : Split g a.actual f) (start : Selective.Starts x w I K) (local_ : Selective.Local x w I K)
    (cheap : Selective.Bounded x w I K) :
    ∃ t j full, Selective.Visible.refresh.Runs ⟨Selective.args w,g⟩ t (Selective.work w) g.keys.card ∧
      Split t.heap j f ∧ SpineOverlay x outer full ∧ full.lookup root = some (headerRow x) ∧
      Packed a.masks full j := by
  obtain ⟨physical,old⟩ := Packed.exists_heap a.masks outer
  have inside := interior a.locs a.shelter
  obtain ⟨view,tags⟩ := projectedGraph live (fun i m => deep_of_interior (inside i m)) inside old
  have entry := packed_incoming live a.incoming a.locs old a.packing a.clear
  have clear (i) (no : ¬a.masks i) (mem : i ∈ x.all.map Loc.addr) : ¬scalarTag physical i := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mem
    exact mt (tags v mv).mp no
  obtain ⟨t,j,run,split,ov,header,_⟩ := Selective.Visible.refresh_runs view logic.bare entry sp start local_
    cheap (fun d v m => clear _ (a.cuts d v m)
      (List.mem_map_of_mem (inAll (b:=d) (by rw [a.incoming.normalized.lanes]; simp [Slice.full,m]) : v ∈ x.all)))
      (fun d i eq => clear _ (a.limits d i eq)) (fun z m kind => clear _ (a.reset z m kind))
  obtain ⟨full,out,mask⟩ := restore_overlay live view ov a.locs old
  refine ⟨t,j,full,run,split,out,?_,mask⟩
  rw [←header]
  refine (mask.keep ?_).symm
  intro m
  exact (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (a.locs _ m)))))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
