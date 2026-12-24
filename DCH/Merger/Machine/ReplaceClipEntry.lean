module

public import DCH.Merger.ApplyLabelWindow
public import DCH.Merger.Machine.ReplaceSourceTape

/-! Apply Shortcuts at the saved pivot, then label its actual output.
Only the endpoint fields, the current packet and two stopped clipped
walks contribute to the changed part of the tape. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open ApplyShortcuts SpliceView Cslib.Algorithms.Lean
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {labels : List EdgeNames}
  {sta : EdgeTape (UpperChain (I.side (!d)).toFinset) EdgeLabels}
local notation "oldLabels_" => List.Forall₂ (NamesAt (cells d A B)) (UpperChain (discretize V G)) labels
local notation "newClip_" => UpperChain (discretize T G)
local notation "current_" => post.chain d

structure ClipEntry (post : SplicePost was t I d p L root l r A B es xs slots) (v : Mem)
    (G : Finset Shortcut) (ms : List MarkedVertex) (labels : List EdgeNames)
    (finger : Reestablish.Cursor (UpperChain (discretize V G)) post.view.old.1) where
  renew : TapeRenewal post v G labels
  clip : LabelPass S V T G ms post.view renew.left.point renew.right.point finger

variable {ms : List MarkedVertex}
  {finger : Reestablish.Cursor (UpperChain (discretize (I.side d).toFinset G)) post.view.old.1}
local notation "owns_" => ApplyShortcuts.Rep S V G ms

theorem BridgeEntry.clip_entry (ent : BridgeEntry post prior v room)
    (legal : LegalReplace I d p L) {lo hi : Point} (left : post.view.leftEnd=some lo) (right : post.view.rightEnd=some hi)
    (rep : owns_) (known : oldLabels_)
    (oldFinger : Reestablish.Cursor (UpperChain (discretize V G)) post.view.old.1) :
    Nonempty (ClipEntry post v G ms labels oldFinger) := by
  obtain ⟨renew⟩ := ent.renew_labels legal left right rep known
  have bounded := (center_sizes post.valid legal.shrinking (u:=renew.left) (v:=renew.right)
    renew.column.1 renew.column.2 rep).2
  obtain ⟨clip⟩ := label_pass post.valid legal.shrinking rep renew.column.1 renew.column.2 oldFinger bounded
  exact ⟨renew,clip⟩

variable (run : ClipEntry post v G ms labels finger)

def ClipEntry.prepared :=
  applyLabels run.clip.at_ post.view.fresh finger.before finger.after run.renew.left.point.1 run.renew.right.point.1

def ClipEntry.tagged :=
  labelCenter run.renew.left run.renew.right xs run.renew.tail_.head? run.prepared.ret.2

/-- Each retired label pays for its two links, the deallocation and
the next step. The fixed term accounts for the end handles. -/
def ClipEntry.work := run.prepared.time+run.tagged.time+4*run.renew.out.old.length+24

theorem ClipEntry.charged :
    run.work≤191*L.length+568 ∧ run.tagged.ret.length≤6*(L.length+2) ∧
    List.Forall₂ (NamesAt (post.chain d)) (UpperChain (discretize T G))
      (run.renew.out.left++run.tagged.ret++run.renew.out.right) := by
  have steps : run.prepared.time≤111*L.length+296 := by
    exact run.clip.time.trans_eq (congrArg (fun z : List Point => 111*z.length+296) post.fresh)
  have exact_ : run.prepared.ret.2=centerPart (UpperChain (discretize T G)) run.renew.left.point.1 run.renew.right.point.1 :=
    run.clip.center
  unfold work tagged
  rw [exact_]
  refine ⟨?_,run.renew.space,run.renew.out.updated⟩
  have emitted := run.renew.time
  have released := run.renew.out.retired
  omega

end DCH.Merger.Physical.PaperReplace
