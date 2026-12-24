module

public import DCH.Merger.Machine.ReplaceFrontPorts
public import DCH.Merger.Machine.SourceTripleRead

/-! Use the saved left and right shells and the retiring shell. The previous list decomposition is used only to justify the contents of registers 7 and 8. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {ports : SourceFace.Slots}

def Opened.leftCell (x : Opened s u p L) :=
  x.post.guards.before.getLast?.getD x.post.guards.old

def Opened.rightCell (x : Opened s u p L) :=
  x.post.guards.after_.head?.getD x.post.guards.old

def Opened.probe (x : Opened s u p L) (ports : SourceFace.Slots) (edge : Fields) :=
  readOwners ports edge x.leftCell x.post.guards.old x.rightCell

theorem Opened.Reads.shells (_read_ : x.Reads handle lo hi reuse) (resident : u.Resident s)
    (checked : x.Checked lo hi) :
    Triple (cells d s.A s.B) V x.leftCell x.post.guards.old x.rightCell ∧
    x.v.reg 7=.ptr x.leftCell.addr ∧ x.v.reg 8=.ptr x.rightCell.addr ∧
    x.leftCell.point=lo ∧ x.rightCell.point=hi := by
  obtain ⟨ent⟩ := checked.entry
  obtain ⟨tr,lp,rp,l,r⟩ := checked.bracket.triple (SourceImage.points resident.bridge d) resident.inner
  exact ⟨tr,(ent.ports 7 (by decide)).trans lp,(ent.ports 8 (by decide)).trans rp,l,r⟩

end DCH.Merger.Physical.PaperReplace
