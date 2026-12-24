module

public import DCH.Merger.Machine.CreateTapePaste
public import DCH.Merger.Machine.ReplaceReverseStep

/-! Tie the stationary source reads to the second phase. The labelled update uses the same ordered jobs and the exact list of patches returned by the sweep. -/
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

def Opened.backDraw (x : Opened s u p L) (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep) :=
  writeJobs x.v.heap (headers s.l s.r (!d)) fixed sweep.jobs (x.sweepCall store fixed sweep).ret.1

def Opened.BackTape (x : Opened s u p L) (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep)
    (N : Finset Shortcut) (after : Point → EdgeNames) :=
  Pasted (x.post.chain (!d)) S u.K N fixed after sweep.jobs (x.backDraw store fixed sweep).ret

theorem RepairTrace.ReverseStep.backTape (step : r.ReverseStep store fixed sweep N)
    (ok : r.Checked lo hi csp) (stored : store.Linked s d u.K fixed) :
    (∃after,x.BackTape store fixed sweep N after) ∧
    (x.backDraw store fixed sweep).time≤104*(x.sweepCall store fixed sweep).time := by
  obtain ⟨entry⟩ := ok.start.entry
  have same : x.post.chain (!d)=cells (!d) s.A s.B := by cases d <;> rfl
  have ps := entry.scene.points (!d)
  rw [fixedSide] at ps
  have data : Reader (x.post.chain (!d)) x.v.heap (headers s.l s.r (!d)) S u.K store.ranges fixed :=
    ⟨stored.1.2.1,entry.scene.sources (!d),ps,stored.1.1,by rw [same];exact stored.2⟩
  obtain ⟨_,_,_,_,run⟩ := step
  obtain ⟨order,valid⟩ := run.queue.valid (Z:=reverseZone S T u.G) run.sub
  have active := (ok.reverse_fields stored).1.active
  have cover := fun j m => Sites.tape_cover r.slice.reverse active (valid j m)
  obtain ⟨written,charge⟩ := data.write_all (edge:=store.edge) (N:=N) cover valid run.installed.aligned
  refine ⟨written.paste order run.installed.off data.names,charge.trans ?_⟩
  simp only [Opened.sweepCall,Sweep.call,TimeM.time_bind,TimeM.time_tick]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)

end DCH.Merger.Physical.PaperReplace
