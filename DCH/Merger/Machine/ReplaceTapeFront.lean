module

public import DCH.Merger.Machine.CreateTapeFront
public import DCH.Merger.Machine.ReplacePairedCall

/-! Rebuild the edited side of the merger from the very buffer, narrowed marker stream and installed cut list of the forward call. -/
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

def RepairTrace.frontJob (r : RepairTrace x) :=
  let a := r.slice.i.toRight.1
  let b := r.slice.j.toLeft.1
  singleJob a b (r.clip.clip.cursor.collect a b)
    (MarkerRead.narrow a b r.slice.edit.window.live.scanRows).ret

def RepairTrace.frontDraw (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames) :=
  let j := r.frontJob
  redrawAt x.v.heap (headers s.l s.r d) tags j.lo j.hi j.buf (refreshLinks edge u.get r.jobs).ret
    (r.forwardCall edge tags).ret.1.2

def RepairTrace.FrontTape (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (P : Finset Shortcut) (after : Point → EdgeNames) :=
  Pasted (x.post.chain d) T r.retained P tags after [r.frontJob] [(r.frontDraw edge tags).ret]

theorem RepairTrace.ForwardStep.frontTape
    (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (resident : u.Resident s) (inc : Incidences u.ranges edge)
    {a : IndexedArchive u.table x.next u.K} (linked : r.Connected edge tags a) :
    (∃after,r.FrontTape edge tags a.G after) ∧
    (r.frontDraw edge tags).time≤104*(r.forwardCall edge tags).time := by
  obtain ⟨left,middle,right,done,_,eq⟩ := linked.1
  obtain ⟨entry⟩ := step.checked.start.entry
  obtain ⟨fr⟩ := step.checked.fringe
  have prior := step.runs.refresh.2.2
  have geo := prior.geometry
  have active (k) (mk : k∈r.retained) := And.intro (geo.effective k mk) (geo.localCut k mk)
  have same : UpperChain (discretize T u.G)=UpperChain (discretize T r.retained) :=
    chain_eq_closure (by rw [discretize_exact,discretize_exact,r.region])
  have data : Reader (x.post.chain d) x.v.heap (headers s.l s.r d) T r.retained r.updatedRanges tags :=
    ⟨prior.extents,entry.scene.sources d,entry.scene.points d,geo.effective,by rw [←same];exact step.labels.matchesAt⟩
  have plan := (fr.forward_plan r.slice.edit).retain r.region
  obtain ⟨low,high⟩ := fr.protected_limits r.slice.edit active
  have run := data.front (rows:=r.frontJob.rows) r.clip.clip.cursor same (Set.Ioo_subset_Icc_self fr.guard_span)
    plan (step.runs.links resident inc).1 (fr.tape_cover active) low high done
  rw [eq]
  refine ⟨run.1,run.2.trans (Nat.mul_le_mul_left 104 ?_)⟩
  let j := r.frontJob
  let edges := (refreshLinks edge u.get r.jobs).ret
  let calls := samples x.v.heap (headers s.l s.r d) tags
  have bill := (onHeap_cost j.lo j.hi r.clip.clip.cursor edges x.v.heap (headers s.l s.r d) tags
    r.slice.edit.window.live.scanRows).2.1
  simp only [installForward,TimeM.time_bind] at bill
  simp only [RepairTrace.forwardCall,TimeM.time_bind]
  change (place j.lo j.buf edges calls j.rows).time≤_+
    (onHeap j.lo j.hi r.clip.clip.cursor edges x.v.heap (headers s.l s.r d) tags r.slice.edit.window.live.scanRows).time
  rw [bill]
  exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.add_le_add_right (Nat.le_add_left ..) _) (Nat.le_add_left ..))

end DCH.Merger.Physical.PaperReplace
