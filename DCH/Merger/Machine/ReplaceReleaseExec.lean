module

public import DCH.Merger.Machine.ReplaceReleaseCall
public import DCH.Merger.Machine.ReplaceReleaseQuiet

/-! The caller combines the measured packet, branch actions, recycling and return. The state bundles the saved event fields with the cabinet. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {X : Finset Point}


namespace Reclaim
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {index : FieldsAt} {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}
  {lost : List Row} {issued : List Bundle}

structure Depot (I : Inputs) (d : Bool) (X : Finset Point) where
  cabinet : Cabinet I d X
  fields : FieldsAt

def Depot.Valid (w : Depot I d X) := Ready w.cabinet w.fields
def Depot.phi (w : Depot I d X) (csp : ℕ) := charge w.cabinet csp
def Depot.space (w : Depot I d X) := w.cabinet.image.heap.keys.card
def Depot.loc (w : Depot I d X) := w.cabinet.locators

def finalResult {Y : Inputs} (out : CallResult (Cabinet Y d X)) (index : FieldsAt)
    (lost : List Row) (issued : List Bundle) : CallResult (Depot Y d X) :=
  let job := clean out.state.image.heap index lost issued
  let result := Depot.mk (cleaned out.state index lost issued) job.ret.2
  ⟨result,out.output,out.time+job.time,out.peak+job.time⟩

inductive Schedule (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (handle : ℕ) (reuse : Point→Option ℕ) (csp : ℕ) :
    {X : Finset Point} → Cabinet I d X → CallResult (Cabinet (I.replace d p L) d X) →
    List Row → List Bundle → Prop where
  | contact {f : Cabinet I d (I.side (!d)).toFinset} {lo hi : Point} {lost issued}
      (t : Cabinet.Trace f p L) (run : t.Runs handle lo hi reuse csp)
      (captured : Captured t lost issued) : Schedule I d p L handle reuse csp f t.result lost issued
  | blank {f : Cabinet I d (I.side (!d)).toFinset} {lo hi : Point}
      (t : Cabinet.BlankTrace f p L lo hi) (run : t.Runs handle reuse) :
      Schedule I d p L handle reuse csp f t.result [] []

theorem Schedule.execution {out : CallResult (Cabinet (I.replace d p L) d X)}
    (run : Schedule I d p L handle reuse csp f out lost issued) :
    ∃lo hi,Cabinet.Branch I d p L handle lo hi reuse csp f out := by
  cases run with
  | contact t done_ _ => exact ⟨_,_,.contact (.contact t done_)⟩
  | blank t done_ => exact ⟨_,_,.blank t done_⟩

inductive Run (w : Depot I d X) (handle : ℕ) (L : List Point) (reuse : Point→Option ℕ)
    (csp : ℕ) : {Y : Inputs} → CallResult (Depot Y d X) → Prop where
  | keep (same : (w.cabinet.test handle L).ret=true) :
      Run w handle L reuse csp (finalResult (w.cabinet.keepResult handle L) w.fields [] [])
  | replace {p : Point} {out : CallResult (Cabinet (I.replace d p L) d X)} {lost issued}
      (pivot : w.cabinet.readAt handle=some p) (diff : (w.cabinet.test handle L).ret=false)
      (install : (Metered.entry w.cabinet.image.heap d handle L reuse).ret=
        entryStore (sourceEntry d) (sourceState w.cabinet.image.heap d) handle L reuse)
      (pass : Schedule I d p L handle reuse csp w.cabinet out lost issued) :
      Run w handle L reuse csp (finalResult (w.cabinet.installed handle L reuse out) w.fields lost issued)

theorem Run.source {w : Depot I d X} {Y : Inputs} {ret : CallResult (Depot Y d X)}
    (run : Run w handle L reuse csp ret) :
    ∃(out : CallResult (Cabinet Y d X)),∃lost issued,Cabinet.Step w.cabinet handle L reuse csp out ∧
      ret=finalResult out w.fields lost issued := by
  cases run with
  | keep same => exact ⟨_,_,_,.keep same,rfl⟩
  | replace pivot diff install pass =>
    obtain ⟨_,_,branch⟩ := pass.execution
    exact ⟨_,_,_,.splice pivot diff install branch,rfl⟩

end Reclaim

end DCH.Merger.Physical.PaperReplace
