module

public import DCH.Merger.Machine.ReplaceThreadTrace
public import DCH.Merger.Machine.ReplaceTableCall
public import DCH.Merger.SearchSpineBlank
public import DCH.Merger.Machine.ReplaceTurnStep

/-! Charge the two pin streams to the very redraws of the
cabinet call. Both the time and the workspace include their output
and the transient lists used to write attachments. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

open Reclaim
namespace Threaded

variable {reuse : Point→Option ℕ} {csp handle : ℕ}
variable {g h : ReversePatch.Links.Store} {time : ℕ}

variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}

variable {Y : Inputs} {w : Depot I d X} {b : CallResult (Depot Y d X)}
  {index : FieldsAt} {lost : List Row} {issued : List Bundle}


variable {book now : Spine.PinTables}

def draw (tr : Cabinet.Trace f₀ p L) :=
  (tr.repair.frontDraw f₀.arc.edge tr.tags).time+
  (tr.opened.backDraw f₀.store f₀.fixed tr.sweep).time

theorem draw_cost (tr : Cabinet.Trace f₀ p L) : draw tr≤tr.result.time ∧ draw tr≤tr.result.peak := by
  simp only [draw,Cabinet.Trace.result,Cabinet.Trace.main,appendWork,RepairTrace.withShells,
    RepairTrace.withPorts,RepairTrace.threaded]
  constructor <;> omega

theorem tables (action : tr.Runs handle lo hi reuse csp) (ok : f₀.Valid)
    (legal : LegalReplace I d p L) (held : f₀.arc.threaded g)
    (prior : f₀.arc.anchored book) (bound : reversible f₀)
    (run : tr.repair.UpdateThreads lo hi g h time)
    (ready : tr.result.state.arc.threaded h) :
    ∃now bill, tr.repair.UpdateTables lo hi f₀.arc.edge tr.tags f₀.store f₀.fixed tr.sweep book now g h bill ∧
      tr.result.state.arc.anchored now ∧ bill≤5*time+8*draw tr+504*L.length+5285 := by
  have decode := action.forward.decode action.source ok.shelled.index
    ok.shelled.stationed.ported.tapes.base.main.links
  obtain ⟨data,found,_⟩ := action.decoded
  have visible : f₀.Contact lo hi := by
    by_contra missing
    have empty := decode.2.1.mpr missing
    rw [found] at empty
    cases empty
  exact run.attached action.forward.checked legal visible action.source action.reverse
    action.joined action.edges held prior bound ready

theorem blank_tables (action : silent.Runs handle reuse)
    (prior : f₀.arc.anchored book) (bound : reversible f₀) :
    silent.result.state.arc.anchored book :=
  Spine.Anchored.blank prior bound action.renewed

structure Completed (f : Cabinet I d X) (L : List Point) (csp : ℕ)
    (b : CallResult (Depot Y d X)) (h : ReversePatch.Links.Store)
    (now : Spine.PinTables) (bill : ℕ) : Prop where
  tables : b.state.cabinet.arc.anchored now
  used : ∃time,Charged f L csp b.state.cabinet h time ∧
    bill≤5*time+8*b.time+504*L.length+5285 ∧ bill≤5*time+8*b.peak+504*L.length+5285

end Threaded
end DCH.Merger.Physical.PaperReplace
