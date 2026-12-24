module

public import DCH.Merger.Machine.ReplaceTapeCall
public import DCH.Merger.Machine.SourceFaceBudget

/-! Renew the stationary shell fields from precisely the strips produced by the second pass. -/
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

def Opened.backPorts (x : Opened s u p L) (store : CutStore) (fixed : Point → EdgeNames)
    (sweep : Sweep) (ports : SourceFace.Slots) :=
  writePorts x.v.heap (headers s.l s.r (!d)) fixed ports sweep.jobs (x.backDraw store fixed sweep).ret

theorem RepairTrace.ReverseStep.update_ports (back : r.ReverseStep store fixed sweep N)
    (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (written : r.TapeWrites edge tags store fixed sweep a newTags newFixed)
    (stored : store.Linked s d u.K fixed) (index : PortIndex (cells (!d) s.A s.B) S u.K ports) :
    let out := x.backPorts store fixed sweep ports
    PortIndex (cells (!d) img.A img.B) S N out.ret ∧ out.time≤7*(x.backDraw store fixed sweep).time := by
  obtain ⟨entry⟩ := step.checked.start.entry
  have same : x.post.chain (!d)=cells (!d) s.A s.B := by cases d <;> rfl
  have ps := entry.scene.points (!d)
  rw [fixedSide] at ps
  obtain ⟨_,_,_,_,run⟩ := back
  obtain ⟨_,valid⟩ := run.queue.valid (Z:=reverseZone S T u.G) run.sub
  have size : sweep.jobs.length=(x.sweepCall store fixed sweep).ret.1.length :=
    run.installed.aligned.length_eq
  have scan (j) (m : j∈sweep.jobs) : Scanned S u.K j.lo j.hi j.buf.middle := by
    obtain ⟨_,cur,pos,buf⟩ := (valid j m).scan
    rw [buf]
    exact (cursor_read cur pos).2.1
  rw [step.cells_after]
  exact Pasted.write_ports (ps':=(x.sweepCall store fixed sweep).ret.1) written.back size
    (entry.scene.sources (!d)) ps (by rw [same];exact index) (by rw [same];exact stored.2) scan

end DCH.Merger.Physical.PaperReplace
