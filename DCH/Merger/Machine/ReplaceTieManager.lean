module

public import DCH.Merger.Machine.ReplaceTiePaid
public import DCH.Merger.TieSend
public import DCH.Merger.Machine.RetainedCall

import Mathlib.Tactic

/-! Keep a single external locator per visible coordinate. Each locator carries its original value and a direct pointer to the currently exposed internal record. -/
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

def Core.value (s : Core f) (i : ℕ) : TimeM ℕ Point := do
  let record ← s.find i
  pure record.pt

theorem Stored.value (h : f.Suitable stock_) (ok : Allowed R I) (s : Stored C b0 I H loc)
    (q : Point) (m : q∈I.visible) :
    (b0.value ((loc.locate ∘ C.top I H) q)).ret=q ∧
    (b0.value ((loc.locate ∘ C.top I H) q)).time=6 := by
  simp only [Core.value,TimeM.ret_bind,TimeM.time_bind,TimeM.time_pure,TimeM.ret_pure,
    Function.comp_apply,s.cell h ok (visible_point m),Core.find_time]
  exact ⟨rfl,rfl⟩

structure Manager (f : Rim.Frame) where
  core : Core f
  book : Tie.Book

def Manager.size (v : Manager f) := v.core.size+v.book.size+2
def Manager.phi (v : Manager f) := v.core.phi
def Manager.table (v : Manager f) (name : Point → ℕ) := v.book.loc name

def Managed (C : Tie.Coding R) (v : Manager f) (I : Inputs) (name : Point → ℕ) : Prop :=
  ∃H loc,Flags I H ∧ Stored C v.core I H loc ∧
    v.book.Issued (Tie.Book.scope I) name (loc.locate ∘ C.top I H)

variable {v u : Manager f} {name : Point → ℕ} {ans : CallResult (Manager f)}
local notation "scope_" => Tie.Book.scope I
local notation "refs_" => LocatorTable.locate loc ∘ Tie.Coding.top C I H
local notation "rep_" => Managed C v I name
local notation "newName_" => Tie.Book.extend (Tie.Book.next (Manager.book v)) name (Inputs.report I (I.replace d p L))
local notation "origin_" => Tie.Book.extend 0 (fun _ => 0) (Inputs.visible I)

theorem Managed.locators (s : rep_) : (v.table name).Valid I ∧
    (∀q∈I.visible,v.book.read (name q)=some q) ∧
    (∀q∈I.visible,name q<v.book.next) := by
  obtain ⟨_,_,_,_,links⟩ := s
  have r (q : Point) (m : q∈I.visible) := links.read (Tie.Book.mem_scope.mpr m)
  exact ⟨r,r,fun _ m => links.allocated _ (Tie.Book.mem_scope.mpr m)⟩

theorem Managed.size (s : rep_) : v.size≤1164*(1+I.left.length+I.right.length) := by
  obtain ⟨_,_,_,rows,links⟩ := s
  have core := rows.size
  have book : v.book.size≤I.visible.length := Tie.Book.Issued.space (xs:=I.visible) links
  have shown := Creation.visible_length I
  unfold Manager.size
  omega

def issue (out : CallResult (Core f)) : CallResult (Manager f) :=
  let init := Tie.Book.emit out.state.value .blank out.output
  let s : Manager f := ⟨out.state,init.ret.1⟩
  ⟨s,init.ret.2,out.time+init.time+6,out.peak+s.size+init.time+6⟩

def Create (C : Tie.Coding R) (I : Inputs) (ans : CallResult (Manager f)) :=
  ∃out,Build C I out ∧ ans=issue out

def createRate := buildRate+1200

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
