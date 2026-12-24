module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Capture
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecSnapshot
import Mathlib.Tactic

/-! Save the two old mixed-edge contacts and four affected source records before
the owner index is cleared. A record can occur in several input slots. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Cost
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath Extract
open FingerTree24Mut (Step)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open Finish Finish.Codec

theorem capture_compressed {x : Data} {base g h f k : Heap} {root : ℕ} {tab : IncidentTable}
    {a : Anchors} {lo hi : Loc} {b : Bool} {s : Bank} {I : Inputs}
    {K : Finset Point} {u : Name}
    (live : LiveGraph x root base g tab) (ov : SpineOverlay x g h)
    (logic : Logical x I K u) (near : DisjointCoreFront.Neighbors x b a lo hi)
    (packed : Compressed x h k)
    (sp : Split s.heap k f) (ptr : s.reg 0 = .ptr a.pivot.addr) :
    ∃ t, capture.Runs s t 200 s.size ∧ t.heap = s.heap ∧ Recorded t.reg x lo a.pivot hi := by
  let z : Bank := ⟨s.reg,h⟩
  have split : Split z.heap h ∅ :=
    ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  obtain ⟨t,ev,_,result⟩ := capture_exec live.view ov logic near split ptr
  have go : captureStep.exec s = some ⟨t.reg,s.heap⟩ :=
    (bypass_exec (tape:=s.heap) (by decide) ev fun _ _ rd =>
      ⟨_,sp.read (packed.read rd),fun _ n => compress_other n⟩).2
  exact ⟨_,(Step.sound _ 4 go).1.mono (by decide) le_rfl,rfl,result⟩

end DCH.Unified.Merger.PhysMergerFinal.Cost
