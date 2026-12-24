module

public import DCH.Merger.Machine.ReplaceTieTransfer

import Mathlib.Tactic

/-! Charge the packet walk to the same internal execution. The result records the coded output and the actual heap locators of all surviving records. -/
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

local notation "code_" => Tie.Coding.top C I H p
local notation "tags_" => List.map (Tie.Coding.send C) ms

def finish (s : Core f) (d : Bool) (ms : List Tie.Mark) (L : List Point)
    (raw : CallResult (Bordered.State f)) : CallResult (Core f) :=
  let labels := stampPacket s.raw d s.fields L ms
  let state : Core f := ⟨raw.state,labels.ret⟩
  ⟨state,raw.output,raw.time+labels.time+12,s.size+raw.peak+state.size+labels.time+12⟩

def Strike (s : Core f) (d : Bool) (id : ℕ) (ms : List Tie.Mark) (L : List Point)
    (out : CallResult (Core f)) :=
  ∃raw,(Bordered.ops f).replace s.raw d id L raw ∧ out=finish s d ms L raw

def strikeRate := Bordered.rate+2400

structure Struck (C : Tie.Coding R) (s : Core f) (I Y : Inputs) (H K : Finset Point)
    (loc next : LocatorTable) (ms : List Tie.Mark) (out : CallResult (Core f)) : Prop where
  valid : Stored C out.state Y K next
  output : out.output=((C.paint H I).report (C.paint K Y)).map next.locate
  stable : ∀q∈(C.paint H I).points,q∈(C.paint K Y).points → next.locate q=loc.locate q
  work : out.time+out.state.phi≤s.phi+strikeRate*(1+ms.length+out.output.length)
  space : out.peak≤strikeRate*(1+I.left.length+I.right.length+ms.length)

private theorem combined {k t φ ψ n a b r peak start stop m extra : ℕ}
    (c : t+ψ≤φ+k*(1+n+r)) (u : peak≤k*(1+a+b+n))
    (x : start≤1160*(1+a+b)) (y : stop≤1160*(1+m)) (v : m≤a+b+n)
    (s : extra≤31*n+3) :
    t+extra+12+ψ≤φ+(k+2400)*(1+n+r) ∧
    start+peak+stop+extra+12≤(k+2400)*(1+a+b+n) := by
  rw [Nat.add_mul,Nat.add_mul]
  constructor <;> omega

theorem Shape.strike (h : f.Suitable stock_) (form : Shape C I H d p ms Y K)
    (ok : Stored C b0 I H loc) :
    ∃out,Strike b0 d (loc.locate code_) ms tags_ out := by
  have now := form.now.domain C K
  rw [←form.effect] at now
  obtain ⟨raw,run⟩ := Bordered.replace_total h ok.ready (form.old.domain C H) form.legal now
  exact ⟨_,raw,run,rfl⟩

theorem Strike.correct (h : f.Suitable stock_) (form : Shape C I H d p ms Y K)
    (ok : Stored C b0 I H loc) (exec : Strike b0 d (loc.locate code_) ms tags_ out) :
    ∃next,Struck C b0 I Y H K loc next ms out := by
  obtain ⟨raw,run,rfl⟩ := exec
  have now := form.now.domain C K
  rw [←form.effect] at now
  have old := form.old.domain C H
  have receipt := Bordered.receipt h ok.ready old form.legal now form.removed run
  obtain ⟨next,post⟩ := Bordered.replace_correct h ok.ready old form.legal now run
  rw [form.effect] at post
  obtain ⟨valid,fee⟩ := form.transfer ok post.valid receipt
  have work := post.work
  have space := post.peak
  have final_ := valid.size
  simp only [Tie.Coding.paint,List.length_map] at space
  rw [Nat.add_assoc 1] at final_
  rw [List.length_map] at work
  obtain ⟨paid,limit⟩ := combined work space ok.size final_ form.volume fee
  exact ⟨next,valid,post.ordered,post.stable,paid,limit⟩

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
