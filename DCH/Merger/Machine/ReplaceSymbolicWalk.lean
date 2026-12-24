module

public import DCH.Merger.Machine.ReplaceSymbolicSpec
public import DCH.Merger.Machine.ReplaceRimHistory

import Mathlib.Tactic

/-! Legal histories in the full public domain. The ledger records the actual handle, report, work, peak, residual credit and live size at every call. -/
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


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

variable {scale : Scale} {w : State scale} {s : Setting} {out : CallResult (State scale)}
  {loc : LocatorTable} {R : Relation}
local notation "arena_" => (Ultrafilter.toFilter (Scale.filter scale))

local notation "rate_" => Specialized.rate
local notation "first_" => Tie.Book.first I
local notation "before_" => 1+I.left.length+I.right.length
local notation "initial_" => Specialized.rate*(1+I.left.length+I.right.length)
local notation "actual_" => Operations.replace (ops scale) w d (LocatorTable.locate loc p) L
local notation "report_" => Inputs.report I (I.replace d p L)
local notation "newNames_" => Tie.Book.extend (State.serial w) (LocatorTable.locate loc)
  (Inputs.report I (I.replace d p L))

open PaperReplace.Extended (Request finish budget)
variable {cs : List Request} {c : Request} {z : State scale} {last : LocatorTable}

def Legal : Inputs → List Request → Prop
  | _,[] => True
  | I,c::cs => LegalReplace I c.side c.pivot c.fresh ∧ Legal (c.apply I) cs

structure Entry where
  handle : ℕ
  output : List ℕ
  time : ℕ
  peak : ℕ
  credit : ℕ
  resident : ℕ

def record (i : ℕ) (r : CallResult (State scale)) : Entry :=
  ⟨i,r.output,r.time,r.peak,r.state.credit,r.state.volume⟩

def ticks (es : List Entry) : ℕ := (es.map Entry.time).sum

def successor (w : State scale) (loc : LocatorTable) (I Y : Inputs) (v : State scale) :=
  table v (Tie.Book.extend w.serial loc.locate (I.report Y))

inductive Walk (scale : Scale) : Inputs → State scale → LocatorTable → List Request →
    State scale → LocatorTable → List Entry → Prop where
  | nil {I : Inputs} {w : State scale} {loc : LocatorTable} (ready : Rep w I loc) : Walk scale I w loc [] w loc []
  | cons {I : Inputs} {w : State scale} {loc : LocatorTable} {c : Request} {r : CallResult (State scale)} {cs : List Request} {z : State scale} {last : LocatorTable} {es : List Entry}
      (ready : Rep w I loc)
      (edit : LegalReplace I c.side c.pivot c.fresh)
      (run : (ops scale).replace w c.side (loc.locate c.pivot) c.fresh r)
      (tail : Walk scale (c.apply I) r.state (successor w loc I (c.apply I) r.state) cs z last es) :
      Walk scale I w loc (c::cs) z last (record (loc.locate c.pivot) r::es)

variable {es : List Entry}

theorem walk (ready : Rep w I loc) (legal : Legal I cs) :
    ∃z last es,Walk scale I w loc cs z last es := by
  induction cs generalizing I w loc with
  | nil => exact ⟨_,_,_,.nil ready⟩
  | cons c cs ih =>
    obtain ⟨edit,later⟩ := legal
    obtain ⟨r,run⟩ := replace_total ready edit
    obtain ⟨_,_,_,tail⟩ := ih (replace_correct ready edit run).1 later
    exact ⟨_,_,_,.cons ready edit run tail⟩

theorem Walk.paid (trace : Walk scale I w loc cs z last es) :
    Rep z (finish I cs) last ∧ es.length=cs.length ∧
      ticks es+z.credit≤w.credit+rate_*budget I cs := by
  induction trace with
  | nil ready => exact ⟨ready,rfl,by simp [ticks,budget]⟩
  | @cons I w loc c r cs z last es ready edit run _ ih =>
    obtain ⟨_,order,_,cost,_⟩ := replace_correct ready edit run
    rw [order,List.length_map] at cost
    refine ⟨ih.1,congrArg Nat.succ ih.2.1,?_⟩
    change r.time+ticks es+z.credit≤_
    rw [budget,Nat.mul_add,Request.size]
    have tail := ih.2.2
    change r.time+r.state.credit≤w.credit+rate_*(1+c.fresh.length+(I.report (c.apply I)).length) at cost
    omega

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
