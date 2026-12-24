module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinPurge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinReverseCover
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinRoute
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinChanges
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Range.Lead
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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace OpenPin
open PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open TieBookWrapper (Row)
variable {m : Reader} {vs' : View} {v : Loc} {g before : Heap}
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open PinCourse Set SpineCore.Init
variable {x : Data} {w : Loc} {t : Params} {A : Inputs} {c : Columns}


variable {k : Heap} {y : Data} {gone : List SiteData} {row : Row} {j : ℕ}

theorem Detached.was (a : Detached x y h g k gone)
    (lk : k.lookup j = some row) (yes : row 8 ≠ .nil) :
    g.lookup j = some row := by
  have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [a.mask.keys,Finmap.mem_keys] at m
  obtain ⟨s,old⟩ := Finmap.mem_iff.mp m
  obtain ⟨t,up,e⟩ := a.writes _ _ old
  cases Option.some.inj (lk.symm.trans up)
  cases e.resolve_right (fun q => yes q.1)
  exact old

theorem Detached.other (a : Detached job.x y h g k gone) (inside : gone ⊆ spine job.x)
    (lk : g.lookup j = some row) (ptr : row 8 = .ptr z.addr)
    (mz : z ∈ spine job.x) (off : z ∉ gone) :
    k.lookup j = some row := by
  obtain ⟨t,up,e⟩ := a.writes _ _ lk
  rcases e with rfl | ⟨_,q,mq,eq⟩
  · exact up
  obtain ⟨_,_,_,_,live,_,_⟩ := job.post.indices
  have unique := SpineBack.unique live.origin.choose_spec.1
  have same : z = q := List.inj_on_of_nodup_map unique mz (inside mq)
    (Word.ptr.inj (ptr.symm.trans eq))
  exact (off (same.symm ▸ mq)).elim

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
