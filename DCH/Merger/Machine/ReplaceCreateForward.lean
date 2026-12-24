module

public import DCH.Merger.Machine.ReplaceHousedCall
public import DCH.Merger.Machine.CreateCutCost

/-! The edited-chain half of Create Shortcuts on the reached heap. The selected window, label stream, post-splice extent list and owner writes are those from the same Replace trace. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

def RepairTrace.retained (r : RepairTrace x) :=
  SpliceView.retain u.G (ApplyShortcuts.apply r.clip.clip.at_ L).discard

def RepairTrace.jobs (r : RepairTrace x) :=
  ShortcutExtentRepair.writes (r.clip.clip.at_.owners L) u.get

def RepairTrace.updatedRanges (r : RepairTrace x) :=
  u.ranges.filterMap (ShortcutExtentRepair.after r.jobs)

def RepairTrace.updatedLabels (r : RepairTrace x) :=
  r.clip.renew.out.left++r.clip.tagged.ret++r.clip.renew.out.right

theorem RepairTrace.region (r : RepairTrace x) :
    clippedRegion (upperClosure T) r.retained=clippedRegion (upperClosure T) u.G := by
  have same := r.clip.clip.region
  rw [x.post.fresh] at same
  exact same

def RepairTrace.forwardCall (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames) :
    TimeM ℕ LinkResult := do
  let changed ← refreshLinks edge u.get r.jobs
  ClipAccess.onHeap r.slice.i.toRight.1 r.slice.j.toLeft.1 r.clip.clip.cursor changed
    x.v.heap (headers s.l s.r d) tags r.slice.edit.window.live.scanRows

def RepairTrace.Labels (r : RepairTrace x) (tags : Point → EdgeNames) :=
  ClipAccess.Tags (x.post.chain d) (UpperChain (discretize T u.G)) r.updatedLabels tags

theorem RepairTrace.label_projection (r : RepairTrace x) :
    ∃tags,r.Labels tags :=
  ClipAccess.tags (upperChain_increasing _) r.clip.charged.2.2

theorem RepairTrace.Runs.links (run : r.Runs handle lo hi reuse) (resident : u.Resident s)
    (inc : Incidences u.ranges edge) :
    let out := refreshLinks edge u.get r.jobs
    Incidences r.updatedRanges out.ret ∧ out.time≤102 := by
  have source := r.clip.clip.source
  have rep : ApplyShortcuts.Rep S V u.G r.clip.clip.at_.chain :=
    source.symm ▸ resident.marks.geometry
  have got := r.clip.clip.at_.correct L rep
  exact refresh_correct resident.marks.extents resident.marks.handles got inc run.refresh.2.2.extents.order

theorem RepairTrace.Checked.forward (ok : r.Checked lo hi csp) (run : r.Runs handle lo hi reuse)
    (resident : u.Resident s) (inc : Incidences u.ranges edge) (labels : r.Labels tags) :
    let out := r.forwardCall edge tags
    r.slice.edit.Installed r.region r.updatedRanges out.ret ∧
    out.time≤4764*L.length+306*r.slice.edit.window.live.records.length+42334 := by
  obtain ⟨entry⟩ := ok.start.entry
  obtain ⟨fringe⟩ := ok.fringe
  obtain ⟨links,charge⟩ := run.links resident inc
  have updated := run.refresh.2.2
  have rep := updated.geometry
  obtain ⟨installed,total⟩ := ClipAccess.from_labels fringe r.slice.edit r.clip.clip.cursor r.region
    updated.extents links (fun g m => ⟨rep.effective g m,rep.localCut g m⟩) rep.separate
    labels (entry.scene.sources d) (entry.scene.points d)
  rw [x.post.fresh] at total
  simp only [RepairTrace.forwardCall,TimeM.ret_bind,TimeM.time_bind]
  exact ⟨installed,by omega⟩

end DCH.Merger.Physical.PaperReplace
