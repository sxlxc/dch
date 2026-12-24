module

public import DCH.Merger.Machine.ReplaceTieForms

import Mathlib.Tactic

/-! The first internal call runs only when the owner test fails. Consume its singleton report to get the pivot handle for the actual edit. No search for the hidden occurrence is performed. -/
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

local notation "mid_" => Tie.prepare I H d p
local notation "last_" => Tie.retire (Tie.prepare I H d p) d p
local notation "during_" => Tie.Coding.paint C (Tie.prepare I H d p) I
local notation "return_" => Tie.Coding.paint C (Tie.retire (Tie.prepare I H d p) d p) (I.replace d p L)
local notation "init_" => Tie.Coding.top C I H p
local notation "target_" => Tie.Coding.top C I (Tie.prepare I H d p) p
local notation "held_" => Tie.Coding.top C (I.replace d p L) (Tie.retire (Tie.prepare I H d p) d p) p
local notation "step_" => LegalReplace I d p L

structure Gate (f : Rim.Frame) where
  state : Core f
  handle : ℕ
  time : ℕ
  peak : ℕ

def immediate (v : Core f) (id : ℕ) : Gate f :=
  ⟨v,id,(v.find id).time+2,v.size+8⟩

def forwarded (v : Core f) (id : ℕ) (out : CallResult (Core f)) (q : ℕ) : Gate f :=
  ⟨out.state,q,(v.find id).time+out.time+40,v.size+out.peak+46⟩

inductive Expose (C : Tie.Coding R) (v : Core f) (d : Bool) (id : ℕ) : Gate f → Prop where
  | same (test : (v.find id).ret.side=d) : Expose C v d id (immediate v id)
  | lower {out : CallResult (Core f)} {q : ℕ} (test : (v.find id).ret.side≠d)
      (run : Strike v false id (single (v.find id).ret.pt) [C.lower (v.find id).ret.pt] out)
      (one : out.output=[q]) : Expose C v d id (forwarded v id out q)

def exposeRate := strikeRate*3+2400

structure Exposed (C : Tie.Coding R) (v : Core f) (I : Inputs) (H : Finset Point)
    (d : Bool) (p : Point) (loc : LocatorTable) (gate : Gate f) (next : LocatorTable) : Prop where
  valid : Stored C gate.state I (Tie.prepare I H d p) next
  owner : gate.handle=next.locate (C.top I (Tie.prepare I H d p) p)
  stable : ∀q∈I.visible,q≠p →
    next.locate (C.top I (Tie.prepare I H d p) q)=loc.locate (C.top I H q)
  work : gate.time+gate.state.phi≤v.phi+exposeRate
  space : gate.peak≤exposeRate*(1+I.left.length+I.right.length)

variable {gate : Gate f}
local notation "handle_" => LocatorTable.locate loc (Tie.Coding.top C I H p)
local notation "needs_" => leader I H p≠d

theorem owner_read (h : f.Suitable stock_) (ok : Allowed R I) (s : Stored C b0 I H loc)
    (m : p∈I.visible) :
    (b0.find handle_).ret.side=leader I H p ∧ (b0.find handle_).ret.pt=p := by
  rw [s.cell h ok (visible_point m)]
  exact ⟨mark_side ..,rfl⟩

theorem expose (h : f.Suitable stock_) (ok : Allowed R I) (bits : Flags I H)
    (s : Stored C b0 I H loc) (edit : step_) : ∃gate,Expose C b0 d handle_ gate := by
  obtain ⟨side,site⟩ := owner_read h ok s edit.exposed
  by_cases eq : leader I H p=d
  · exact ⟨_,.same (side.trans eq)⟩
  have form := lower_form C ok bits edit eq
  obtain ⟨out,run⟩ := form.strike h s
  obtain ⟨next,done⟩ := Strike.correct h form s run
  have result := done.output
  rw [C.promotion bits ok.subset ok.guard edit eq,List.map_singleton] at result
  exact ⟨_,.lower (fun e => eq (side.symm.trans e)) (by rw [site];exact run) result⟩

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
