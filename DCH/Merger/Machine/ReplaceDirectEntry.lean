module

public import DCH.Merger.Machine.ReplaceDirectBranch
public import DCH.Merger.Machine.ReplaceStep

import Mathlib.Tactic

/-! A locator read and one comparison decide the retained-pivot case. A real splice receives the packet produced by the measured entry routine. -/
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

namespace Model

def InRange (w : Model I d X) (p : Point) (L : List Point) := p∉L → ∃lo hi,w.Interior p lo hi

def test (w : Model I d X) (handle : ℕ) (L : List Point) : TimeM ℕ Bool := do
  let pivot ← w.read handle
  TimeM.tick 5
  match L with
  | [] => pure false
  | q::_ => pure (decide (pivot=some q))

theorem test_time (w : Model I d X) (handle : ℕ) (L : List Point) :
    (w.test handle L).time=10 := by cases L <;> rfl

theorem Valid.test (ok : w.Valid) (legal : changes_) :
    (w.test (w.loc p) L).ret=decide (p∈L) := by
  have point := (ok.read p (upperVertices_subset _ (mem_upperChain.mp legal.exposed))).1
  by_cases kept : p∈L
  · rw [Solo.retain_one ok.legal legal kept]
    simp [Model.test,point]
  cases L with
  | nil => simp [Model.test]
  | cons q qs =>
    have different : p≠q := fun eq => kept (eq ▸ List.mem_cons_self)
    simp [Model.test,point,kept,different]

def keep (w : Model I d X) (handle : ℕ) (L : List Point) : CallResult (Model I d X) :=
  ⟨w,[],(w.test handle L).time+1,w.size⟩

def setup (w : Model I d X) (handle : ℕ) (L : List Point) (reuse : Point → Option ℕ) :=
  (w.test handle L).time+1+(Metered.entry w.source.heap d handle L reuse).time

def finish (w : Model I d X) (handle : ℕ) (L : List Point) (reuse : Point → Option ℕ)
    {Y : Inputs} (out : CallResult (Model Y d X)) : CallResult (Model Y d X) :=
  ⟨out.state,out.output,out.time+w.setup handle L reuse,out.peak+w.setup handle L reuse⟩

inductive Step (w : Model I d X) (handle : ℕ) (L : List Point) (reuse : Point → Option ℕ)
    (csp : ℕ) : {Y : Inputs} → CallResult (Model Y d X) → Prop where
  | keep (same : (w.test handle L).ret=true) : Step w handle L reuse csp (w.keep handle L)
  | splice {p lo hi : Point} {out : CallResult (Model (I.replace d p L) d X)}
      (pivot : (w.read handle).ret=some p) (diff : (w.test handle L).ret=false)
      (packet : (Metered.entry w.source.heap d handle L reuse).ret=
        entryStore (sourceEntry d) (sourceState w.source.heap d) handle L reuse)
      (run : Branch w p L handle lo hi reuse csp out) :
      Step w handle L reuse csp (w.finish handle L reuse out)

end Model

def stepRate (csp : ℕ) := branchRate csp+15
def stepSpace (csp : ℕ) := scratchRate csp (branchRate csp)+143

structure Returned (w : Model I d X) (L : List Point) (csp : ℕ) {Y : Inputs}
    (out : CallResult (Model Y d X)) : Prop where
  valid : out.state.Valid
  read : out.state.locators.Valid Y
  report : out.output=(I.report Y).map out.state.loc
  preserved : ∀q∈I.points,q∈Y.points → out.state.loc q=w.loc q
  events : ∀a∈I.eventSet,a∈Y.eventSet → out.state.source.addr a=w.source.addr a
  work : out.time+out.state.phi csp≤w.phi csp+stepRate csp*(1+L.length+out.output.length)
  scratch : out.peak≤stepSpace csp*(1+I.left.length+I.right.length+L.length)
  live : out.state.size≤128*(1+Y.left.length+Y.right.length)

end Direct

end DCH.Merger.Physical.PaperReplace
