module

public import DCH.Merger.Machine.BridgeGapAtlas

/-! The persistent two-room bridge archive for horizontally separated sources. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice BridgeCode BridgeCode.Capture Overlay

inductive SeparatedArchive (I : Inputs) (src : Bool→List Cell) (h : Storage) (loc : Point→ℕ) (room : Point→Bool→ℕ) : Prop where
  | pair {e g out inc} (gap : gapPartner I e) (rows : GapRows I src e g out inc)
      (stored : ∀b,∀c∈src b,Slots h (loc c.point) (room c.point) (pairData e out inc c.point)) :
      SeparatedArchive I src h loc room
  | empty (none_ : ∀x y,¬(Adjacent (upperVertices I.points) x y ∧ Mixed I.left.toFinset I.right.toFinset x y))
      (stored : ∀b,∀c∈src b,Slots h (loc c.point) (room c.point) (fun _=>none)) :
      SeparatedArchive I src h loc room

end DCH.Merger.Physical.PaperReplace
