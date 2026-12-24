module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchAll
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServicePair
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOverlay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinBoard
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
namespace Repair
variable {x : Data} {before g k dst placed : Heap} {tab : IncidentTable} {w : SpineBack.Window}
  {notes : Notes} {flip : Bool} {J : Inputs} {G : Finset Point} {root : ℕ}

def triple (flip : Bool) : Suite :=
  Banks.join (PinUndo.clean flip) (Banks.join (OpenPin.board.toRoutine 0) (OwnerPatch.scan OwnerPatch.keys) 0) 0

theorem triple_runs (run : Cleared flip notes before g)
    (pass : OpenPin.Runs (tailNotes notes) g k)
    (links : OwnerPatch.Returns (moreNotes notes) k dst) :
    Service before (triple flip) notes dst := by
  intro u ext sp
  obtain ⟨t,go,sep⟩ := run sp
  let v : Store 4096 10 := ⟨notes,u⟩
  let r : Store (128+896) 10 := ⟨v.extra (R:=3072) (K:=1024),t.heap⟩
  obtain ⟨w,fix_,cut⟩ := pass sep
  change (OpenPin.board.toRoutine 0).Runs (r.base (R:=128) (K:=896)) w 3200 t.size at fix_
  let o : OwnerPatch.Bank := ⟨r.extra (R:=128) (K:=896),w.heap⟩
  obtain ⟨out,repair,last⟩ := links o (by
    funext i
    change notes (Fin.natAdd 3072 (Fin.natAdd 128 (Fin.castAdd 832 i))) = notes (Fin.natAdd 3200 (Fin.castAdd 832 i))
    exact congrArg notes (Fin.ext (by simp [Fin.natAdd,Fin.castAdd];omega))) cut
  have other := Banks.runs 0 fix_ repair
  change (Banks.join (OpenPin.board.toRoutine 0) (OwnerPatch.scan OwnerPatch.keys) 0).Runs
    (r.base.extend (r.extra (R:=128) (K:=896))) _ _ _ at other
  rw [Store.extend_base] at other
  have result := Banks.runs 0 go other
  change Routine.Runs _ ((v.base (R:=3072) (K:=1024)).extend (v.extra (R:=3072) (K:=1024))) _ _ _ at result
  rw [Store.extend_base] at result
  have cost : 167111 + 1 + (3200 + 1 + 169) ≤ serviceCost := by
    unfold serviceCost pinCost
    omega
  exact ⟨_,result.mono cost (max_le le_rfl (max_le go.output_size
    (fix_.output_size.trans go.output_size))),last⟩

end Repair

end DCH.Unified.Merger.PhysMergerFinal.Finish
