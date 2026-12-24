module

public import DCH.Merger.Machine.ReplaceTieManager

import Mathlib.Tactic

/-! Creation returns the ordered public names and a ready labelled merger. Charge each public cell and the transfer walk before the first edit. -/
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

variable {gate : Gate f}
local notation "handle_" => LocatorTable.locate loc (Tie.Coding.top C I H p)
local notation "needs_" => leader I H p≠d

variable {v u : Manager f} {name : Point → ℕ} {ans : CallResult (Manager f)}
local notation "scope_" => Tie.Book.scope I
local notation "refs_" => LocatorTable.locate loc ∘ Tie.Coding.top C I H
local notation "rep_" => Managed C v I name
local notation "newName_" => Tie.Book.extend (Tie.Book.next (Manager.book v)) name (Inputs.report I (I.replace d p L))
local notation "origin_" => Tie.Book.extend 0 (fun _ => 0) (Inputs.visible I)

theorem create (h : f.Suitable stock_) (ok : Allowed R I) :
    ∃ans : CallResult (Manager f),Create C I ans := by
  obtain ⟨out,run⟩ := build h ok
  exact ⟨_,out,run,rfl⟩

private theorem combined {a b k m cost credits peak held fee : ℕ}
    (c : cost+credits≤k*(1+a+b)) (p : peak≤k*(1+a+b))
    (l : held≤1164*(1+a+b)) (work : fee=24*m+3) (limit : m≤a+b) :
    cost+fee+6+credits≤(k+1200)*(1+a+b) ∧ peak+held+fee+6≤(k+1200)*(1+a+b) := by
  rw [Nat.add_mul]
  constructor <;> omega

structure Created (C : Tie.Coding R) (I : Inputs) (ans : CallResult (Manager f)) : Prop where
  rep : Managed C ans.state I (Tie.Book.extend 0 (fun _ => 0) I.visible)
  output : ans.output=I.visible.map (Tie.Book.extend 0 (fun _ => 0) I.visible)
  counter : ans.state.book.next=I.visible.length
  cost : ans.time+ans.state.phi≤createRate*(1+I.left.length+I.right.length)
  peak : ans.peak≤createRate*(1+I.left.length+I.right.length)

theorem Create.correct (h : f.Suitable stock_) (ok : Allowed R I) (exec : Create C I ans) :
    Created C I ans := by
  obtain ⟨out,run,rfl⟩ := exec
  obtain ⟨loc,good⟩ := run.correct h ok
  have public_ := Tie.Book.emit_spec (Tie.Book.initial (fun _ => 0) (loc.locate ∘ C.top I ∅))
    (fun _ _ e => e) (Tie.Book.nodup I) (good.stored.value h ok)
  simp only [←good.shown,Set.empty_union] at public_
  obtain ⟨linked,output,len,work⟩ := public_
  have valid : Managed C (issue out).state I origin_ :=
    ⟨∅,loc,Flags.empty I,good.stored,linked⟩
  obtain ⟨time,peak⟩ := combined good.cost good.peak valid.size work (Creation.visible_length I)
  exact ⟨valid,output,len.trans (Nat.zero_add _),time,peak⟩

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
