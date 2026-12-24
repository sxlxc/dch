module

public import DCH.Merger.Machine.ReplaceDirectPeak

import Mathlib.Tactic

/-! One trace connects the locator, the decoder, both certificate phases, public report, shortcut jobs and the successor. Each operation uses the outputs of the preceding calls. -/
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


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))

variable {witness : Interpretation v}
local notation "slab_" => Interpretation.slab witness
local notation "data_" => Interpretation.storage witness
local notation "path_" => Interpretation.guide witness
local notation "interprets_" => Interpretation.Valid witness

structure ContactTrace (v : Model I d S) (p : Point) (L : List Point) where
  entry : Interpretation v
  start : Opened v.source entry.slab p L
  plan : Plan start
  scans : Scans plan
  finish : Outcome scans
  write : Installation start

namespace ContactTrace
variable (t : ContactTrace v p L)

def next : Model (J) d S :=
  t.write.next t.finish t.entry.storage v.moving.store.edge v.fixed.store v.fixed.tags
    t.entry.guide.contacts v.fixed.ports

def localTime := (t.start.localRead t.entry.guide.contacts v.moving.store.edge).time

def writeTime :=
  t.write.work t.scans t.entry.storage v.moving.store.edge v.fixed.store v.fixed.tags
    t.entry.guide.contacts v.fixed.ports

def work (lo hi : Point) :=
  t.localTime+t.finish.work t.entry.storage lo hi+t.writeTime+128

def result (lo hi : Point) : CallResult (Model (J) d S) :=
  let res := t.finish.result
  ⟨t.next,res.output,t.work lo hi,
    peak v.size t.next.size (openPeak v.source.heap L.length) res.peak (t.work lo hi) L.length res.output.length⟩

structure Runs (handle : ℕ) (lo hi : Point) (reuse : Point → Option ℕ) : Prop where
  views : t.entry.Valid
  input : t.plan.Decoded t.entry.guide.contacts v.moving.store.edge
  update : t.finish.Runs t.entry.storage t.entry.guide.contacts handle lo hi reuse
  writes : Writes t.write t.scans v.moving.store.edge v.fixed.store v.fixed.tags

end ContactTrace

inductive ContactCall (I : Inputs) (d : Bool) (p : Point) (L : List Point)
    (handle : ℕ) (lo hi : Point) (reuse : Point → Option ℕ) (csp : ℕ) :
    {X : Finset Point} → Model I d X → CallResult (Model (I.replace d p L) d X) → Prop where
  | run {v : Model I d (I.side (!d)).toFinset} (t : ContactTrace v p L)
      (steps : t.Runs handle lo hi reuse)
      (phase : t.finish.Checked t.entry.storage handle lo hi reuse csp)
      (cuts : Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store v.fixed.tags
        t.entry.guide.contacts v.fixed.ports) : ContactCall I d p L handle lo hi reuse csp v (t.result lo hi)

structure Post (w : Model I d X) (p : Point) (L : List Point) (reuse : Point → Option ℕ)
    (csp : ℕ) (out : CallResult (Model (I.replace d p L) d X)) (budget : ℕ := rate csp) : Prop where
  valid : out.state.Valid
  read : out.state.locators.Valid (I.replace d p L)
  report : out.output=(I.report (I.replace d p L)).map out.state.loc
  preserved : ∀q∈I.points,q∈(I.replace d p L).points → out.state.loc q=w.loc q
  events : ∀a∈I.eventSet,a∈(I.replace d p L).eventSet → out.state.source.addr a=w.source.addr a
  bases : (basesOf w.source.A w.source.B).update (basesOf out.state.source.A out.state.source.B) I d p
    (marshalling w.source.heap d L reuse)
  bill : out.time+out.state.phi csp≤w.phi csp+budget*(1+L.length+out.output.length)
  scratch : out.peak≤scratchRate csp budget*(1+I.left.length+I.right.length+L.length)
  size : out.state.size≤128*(1+(I.replace d p L).left.length+(I.replace d p L).right.length)

end Direct

end DCH.Merger.Physical.PaperReplace
