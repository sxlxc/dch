module

public import DCH.Merger.Machine.ReplaceShellProbe
public import DCH.Merger.Machine.SourceTripleDecode

/-! The owner packet read at entry supplies precisely the Apply Shortcuts cursor and the old clipped predecessor used by this execution. -/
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

def Opened.localRead (x : Opened s u p L) (ports : SourceFace.Slots) (edge : Fields) :=
  decodeOwners ports edge x.leftCell x.post.guards.old x.rightCell

def RepairTrace.LocalInput (r : RepairTrace x) (ports : SourceFace.Slots) (edge : Fields) : Prop :=
  let c := r.clip.clip.at_
  ∃data,(x.localRead ports edge).ret=some data ∧
    c.left=some data.left ∧ c.center=data.center ∧ c.right=some data.right ∧
    x.finger.before.head?=some data.pred

theorem RepairTrace.ForwardStep.decode
    (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (resident : u.Resident s) (index : PortIndex (cells d s.A s.B) V u.G ports)
    (inc : Incidences u.ranges edge) :
    let out := x.localRead ports edge
    out.time≤624 ∧ (out.ret=none ↔ ¬SourceFace.Covered V u.G lo.1 hi.1) ∧
    (SourceFace.Covered V u.G lo.1 hi.1 → r.LocalInput ports edge) := by
  obtain ⟨tr,_,_,left,right⟩ := step.runs.init.shells resident step.checked.start
  let c := r.clip.clip.at_
  have l : c.left.map MarkedVertex.p=some lo :=
    (congrArg SpliceView.leftEnd r.clip.clip.same).trans step.runs.init.left
  have h : c.right.map MarkedVertex.p=some hi :=
    (congrArg SpliceView.rightEnd r.clip.clip.same).trans step.runs.init.right
  have key : c.center.p=x.post.view.old := congrArg SpliceView.old r.clip.clip.same
  obtain ⟨a,la,ml⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨b,lb,mr⟩ := Option.map_eq_some_iff.mp h
  have marks : c.chain=u.marks := r.clip.clip.source
  have ma : a∈u.marks := by rw [←marks];simp [ApplyShortcuts.Cursor.chain,la]
  have mb : b∈u.marks := by rw [←marks];simp [ApplyShortcuts.Cursor.chain,lb]
  have mc : c.center∈u.marks := by rw [←marks];simp [ApplyShortcuts.Cursor.chain]
  have idx := resident.marks
  have own := idx.geometry.owners
  have result := tr.decode idx.extents index inc idx.handles (ml.trans left.symm)
    (key.trans (x.post.old.trans x.post.guards.point.symm)) (mr.trans right.symm)
    (own _ ma) (own _ mc) (own _ mb)
  have iff_ : (x.localRead ports edge).ret=none ↔ ¬SourceFace.Covered V u.G lo.1 hi.1 := by
    rw [←left,←right]
    have valid := (source_adjacent tr.points tr.left tr.before).2.1
    exact result.1.trans (SourceFace.blank_iff idx.extents valid ⟨tr.before.le,tr.after.le⟩).symm
  refine ⟨decode_cost ..,iff_,fun visible => ?_⟩
  obtain ⟨data,found⟩ := Option.ne_none_iff_exists'.mp (mt iff_.mp (not_not.mpr visible))
  have value := result.2 data found
  have pred := idx.predecessor _ mc
  rw [key] at pred
  obtain ⟨old,hit⟩ := pred.cursor
  rw [ApplyShortcuts.cursor_unique old x.finger] at hit
  exact ⟨data,found,by rw [value];exact la,by rw [value],by rw [value];exact lb,by rw [value];exact hit⟩

end DCH.Merger.Physical.PaperReplace
