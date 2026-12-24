module

public import DCH.Merger.Machine.ReplaceTieRows

import Mathlib.Tactic

/-! Build the merger and populate the input fields in the same labelled state used by both possible calls of a public edit. -/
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


namespace Direct.Labelled
open Seeding Rim Tie
open PaperReplace.Extended (Domain)
open Bordered (State)
variable {f : Rim.Frame} {R H K : Finset Point} {Y : Inputs} {C : Tie.Coding R}
  {w z : Bordered.State f} {loc next : LocatorTable} {a b : Tie.Mark}
  {ms : List Tie.Mark}

variable {b0 b1 : Core f} {out : CallResult (Core f)} {raw : CallResult (Bordered.State f)}
local notation "home_" => Tie.Coding.paint C H I
local notation "new_" => Tie.Coding.paint C K Y
local notation "stock_" => Tie.Coding.domain C

def buildResult (C : Tie.Coding R) (I : Inputs) (raw : CallResult (Bordered.State f)) :
    CallResult (Core f) :=
  let x := load C false I.left
  let y := load C true I.right
  let labels := populate raw.state x.ret.1 y.ret.1
  let state : Core f := ⟨raw.state,labels.ret⟩
  let fee := x.time+y.time+labels.time+8
  ⟨state,raw.output,raw.time+fee,raw.peak+state.size+fee⟩

def Build (C : Tie.Coding R) (I : Inputs) (out : CallResult (Core f)) :=
  ∃raw, (Bordered.ops f).create (load C false I.left).ret.2 (load C true I.right).ret.2 raw ∧
    out=buildResult C I raw

def buildRate := Bordered.rate+1300

structure Built (C : Tie.Coding R) (I : Inputs) (out : CallResult (Core f)) (loc : LocatorTable) : Prop where
  stored : Stored C out.state I ∅ loc
  shown : out.output=I.visible.map (loc.locate ∘ C.top I ∅)
  cost : out.time+out.state.phi≤buildRate*(1+I.left.length+I.right.length)
  peak : out.peak≤buildRate*(1+I.left.length+I.right.length)

theorem build (h : f.Suitable stock_) (ok : Allowed R I) : ∃out : CallResult (Core f),Build C I out := by
  obtain ⟨raw,run⟩ := Bordered.create_total h (ok.domain C ∅)
  refine ⟨_,raw,?_,rfl⟩
  rw [(load_spec ..).1,(load_spec ..).1]
  exact run

private theorem combined {m n k cost credits space live left right scan : ℕ}
    (c : cost+credits≤k*(1+m+n)) (p : space≤k*(1+m+n)) (l : live≤1160*(1+m+n))
    (a : left=18*m+3) (b : right=18*n+3) (t : scan=16*(m+n)+28) :
    cost+(left+right+scan+8)+credits≤(k+1300)*(1+m+n) ∧
    space+live+(left+right+scan+8)≤(k+1300)*(1+m+n) := by
  rw [Nat.add_mul]
  constructor <;> omega

theorem Build.correct (h : f.Suitable stock_) (ok : Allowed R I) (exec : Build C I out) :
    ∃loc,Built C I out loc := by
  obtain ⟨raw,run,rfl⟩ := exec
  have x := load_spec C false I.left
  have y := load_spec C true I.right
  rw [x.1,y.1] at run
  obtain ⟨loc,ready,order,cost,peak⟩ := Bordered.create_correct h (ok.domain C ∅) run
  obtain ⟨good,fee⟩ := populate_spec ready ok
  have paid : Stored C (buildResult C I raw).state I ∅ loc := by
    simp only [buildResult,x.1,y.1]
    exact good
  have size := paid.size
  rw [C.visible ok.subset ok.guard,List.map_map] at order
  simp only [Tie.Coding.paint,List.length_map] at cost peak
  have ticks : (populate raw.state (load C false I.left).ret.1 (load C true I.right).ret.1).time=
      16*(I.left.length+I.right.length)+28 := by
    rw [x.1,y.1];exact fee
  obtain ⟨time,space⟩ := combined cost peak size x.2 y.2 ticks
  exact ⟨loc,paid,order,time,space⟩

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
