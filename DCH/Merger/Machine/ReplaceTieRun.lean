module

public import DCH.Merger.Machine.ReplaceTieCreate

import Mathlib.Tactic

/-! The public entry reads the locator and tests the head of the patch. Under the shrinking law the only edit that retains its pivot is a singleton with that same value. -/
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

def entry (v : Manager f) (id : ℕ) (L : List Point) : TimeM ℕ (Option (Point × ℕ × Bool)) := do
  TimeM.tick 9
  match v.book.slot id with
  | none => pure none
  | some (p,ref) => pure (some (p,ref,decide (L.head?=some p)))

theorem entry_time (v : Manager f) (id : ℕ) (L : List Point) : (entry v id L).time=9 := by
  simp only [entry,TimeM.time_bind,TimeM.time_tick]
  split <;> rfl

theorem entry_value (ok : Allowed R I) (edit : step_)
    (links : v.book.Issued scope_ name refs_) :
    (entry v (name p) L).ret=some (p,handle_,decide (p∈L)) := by
  have first := links.get p (Tie.Book.mem_scope.mpr edit.exposed)
  have same : L.head?=some p ↔ p∈L := by
    constructor
    · exact List.mem_of_mem_head?
    · intro m;rw [Solo.retain_one ok.legal edit m];rfl
  simp only [entry,TimeM.ret_bind,first,TimeM.ret_pure,same,Function.comp_apply]

def keep (v : Manager f) (id : ℕ) (L : List Point) : CallResult (Manager f) :=
  ⟨v,[],(entry v id L).time+2,v.size+12⟩

def publish (v : Manager f) (id : ℕ) (p : Point) (L : List Point) (out : CallResult (Core f)) :
    CallResult (Manager f) :=
  let sent := Tie.Book.release out.state.value v.book id p out.output
  let s : Manager f := ⟨out.state,sent.ret.1⟩
  let fee := (entry v id L).time+sent.time+8
  ⟨s,sent.ret.2,out.time+fee,v.size+out.peak+s.size+fee⟩

inductive Replace (C : Tie.Coding R) (v : Manager f) (d : Bool) (id : ℕ)
    (L : List Point) : CallResult (Manager f) → Prop where
  | same {q : Point} {ref : ℕ} (lookup : (entry v id L).ret=some (q,ref,true)) :
      Replace C v d id L (keep v id L)
  | edit {q : Point} {ref : ℕ} {out : CallResult (Core f)}
      (lookup : (entry v id L).ret=some (q,ref,false))
      (run : Patch C v.core d ref L out) :
      Replace C v d id L (publish v id q L out)

theorem replace (h : f.Suitable stock_) (ok : Allowed R I) (ready : rep_)
    (edit : step_) (after : Allowed R (J)) : ∃ans,Replace C v d (name p) L ans := by
  obtain ⟨H,loc,bits,s,links⟩ := ready
  have found := entry_value ok edit (C:=C) (H:=H) (loc:=loc) (v:=v) links
  by_cases same : p∈L
  · rw [decide_eq_true same] at found
    exact ⟨_,.same found⟩
  rw [decide_eq_false same] at found
  obtain ⟨out,run⟩ := patch h ok bits s edit after same
  exact ⟨_,.edit found run⟩

end Direct.Labelled

end DCH.Merger.Physical.PaperReplace
