module

public import DCH.Merger.Machine.ReplaceShellPatch

/-! Publish the edited edge fields in two passes, with the cost of both passes taken from the same clip and redraw trace. -/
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

theorem ClipAccess.redrawAt_size (heap : Storage) (root : ℕ) (get : Point → EdgeNames)
    (j : Job) (edge : Fields) (fresh : List CutGuard) :
    let out := redrawAt heap root get j.lo j.hi j.buf edge fresh
    16*j.buf.middle.length+32*out.ret.rows.length+42≤out.time := by
  simp only [redrawAt,redraw,TimeM.time_bind,TimeM.time_tick,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_pure]
  omega

def RepairTrace.frontPorts (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (ports : SourceFace.Slots) : TimeM ℕ SourceFace.Slots := do
  let localPorts ← r.shellPatch tags ports
  writePorts x.v.heap (headers s.l s.r d) tags localPorts [r.frontJob] [(r.frontDraw edge tags).ret]

theorem RepairTrace.ForwardStep.front_ports
    (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (written : r.TapeWrites edge tags store fixed sweep a newTags newFixed)
    (resident : u.Resident s) (legal : LegalReplace I d p L)
    (index : PortIndex (cells d s.A s.B) V u.G ports) :
    let out := r.frontPorts edge tags ports
    PortIndex (cells d img.A img.B) T a.G out.ret ∧
      out.time≤656*L.length+1310+7*(r.frontDraw edge tags).time := by
  obtain ⟨entry⟩ := step.checked.start.entry
  obtain ⟨fr⟩ := step.checked.fringe
  have same : UpperChain (discretize T u.G)=UpperChain (discretize T r.retained) :=
    chain_eq_closure (by rw [discretize_exact,discretize_exact,r.region])
  have src : ∀q∈UpperChain (discretize T r.retained),NamesAt (x.post.chain d) q (tags q) := by
    rw [←same]
    exact step.labels.matchesAt
  have scan : ∀j∈[r.frontJob],Scanned T r.retained j.lo j.hi j.buf.middle := by
    intro j mem
    obtain rfl := List.mem_singleton.mp mem
    intro q pos
    rw [ClippedChain,r.region]
    exact (cursor_read r.clip.clip.cursor (Set.Ioo_subset_Icc_self fr.guard_span)).2.1 q pos
  obtain ⟨patch,cost⟩ := step.shellPatch resident legal index
  obtain ⟨ready,paid⟩ := Pasted.refresh written.front (entry.scene.sources d) (entry.scene.points d) patch src scan
  have bill : 16*r.frontJob.buf.middle.length+32*(r.frontDraw edge tags).ret.rows.length+42≤
      (r.frontDraw edge tags).time :=
    redrawAt_size x.v.heap (headers s.l s.r d) tags r.frontJob _ _
  rw [step.cells_after]
  simp only [RepairTrace.frontPorts,TimeM.ret_bind,TimeM.time_bind]
  refine ⟨ready,Nat.add_le_add cost (paid.trans ?_)⟩
  simp only [readCount,newPoints,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil]
  omega

end DCH.Merger.Physical.PaperReplace
