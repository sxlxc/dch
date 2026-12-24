module

public import DCH.Merger.Machine.ReplaceMarkedCall

/-! Retain the actual queue history through both branches of Replace. A log is proof data indexed by the caller's splice and the returned heap. It does not allocate machine storage. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L


def SearchLog (post : SplicePost was t I d p L root l r A B es xs slots) (v : Mem)
    (room : Point → Bool → ℕ) (dir : ℕ) (addr : Tagged → ℕ) (h : Storage) :=
  ∃(prior : Point → Bool → ℕ) (ent : BridgeEntry post prior v room) (s : Mem)
    (old : Ray → Option RayRow) (lost born : List Row)
    (input : ent.MarkedDelta s dir addr old lost born), input.Returned h

end DCH.Merger.Physical.PaperReplace
