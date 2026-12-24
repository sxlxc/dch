module

public import DCH.Merger.Machine.ScanPivotActive
public import DCH.Merger.Machine.ReplaceDirectBorderEdit
import Mathlib.Tactic

/-! Run the charged search through the bordered interface. The returned report contains no border points, so the linked cost uses the public report length directly. -/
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


open EqualityIndex.Pivot.Shared.Incremental


namespace Bordered
open Seeding Rim
open PaperReplace.Extended (Domain within_pad lift_bound)
open PaperReplace.Extended.Adapter
variable {f : Rim.Frame} {R : Finset Point} {U : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length
variable {old_ : State f} {loc : LocatorTable} {r : CallResult (State f)}
  {before after k : ℕ}

def Linked (w : State f) (d : Bool) (handle : ℕ) (L : List Point) (before : ℕ)
    (r : CallResult (State f)) (k after : ℕ) : Prop :=
  ∃Y raw,w.store.Linked d handle L (fun _ => none) 125 before raw k after ∧
    r=finish (f:=f) Y raw

theorem Linked.project (exec : Linked old_ d handle L before r k after) :
    (ops f).replace old_ d handle L r := by
  obtain ⟨Y,raw,run,rfl⟩ := exec
  exact ⟨Y,raw,run.project,rfl⟩

def linkedBalance (w : State f) (n : ℕ) := 6000*potential w+n

private theorem compose_call {a b c t g h n m v : ℕ}
    (one : a+b≤c+6000*t) (two : t+g≤h+v*(1+n+m)) :
    a+(6000*g+b)≤6000*h+c+6000*v*(1+n+m) := by
  rw [Nat.mul_assoc 6000 v]
  omega

theorem linked_replace (h : f.Suitable R) (ok : rep old_ I loc) (old : Domain R I)
    (held : old_.store.Available d before) (legal : LegalReplace I d p L) (new_ : Domain R (J)) :
    ∃r k after next,Linked old_ d (loc.locate p) L before r k after ∧
      Returned old_ I (J) loc L r next ∧ r.state.store.Holds d after ∧
      k+linkedBalance r.state after ≤ linkedBalance old_ before+6000*rate*(1+L.length+r.output.length) := by
  have init := ok
  obtain ⟨rfl,ready,rfl⟩ := ok
  have step := h.commute old.within legal.present L
  have geo := new_.geometry h
  rw [←step] at geo
  have policy : ∀q∈L,∀i,(none : Option ℕ)=some i →
      (basesOf old_.store.source.A old_.store.source.B).owns (f.pad old_.inputs) q i :=
    fun _ _ _ e => nomatch e
  have actual := ready.linked held (h.edit old.within new_.within legal)
    (old.geometry h).1 geo.1 (old.geometry h).2 geo.2 (old.inside h legal.present L)
    (reuse:=fun _ => none) policy (le_refl 125)
  rw [step] at actual
  obtain ⟨raw,work,n,run,stored_,paid⟩ := actual
  have exec : Linked old_ d (old_.store.loc p) L before
      (finish (f:=f) (old_.inputs.replace d p L) raw) work n := ⟨_,_,run,rfl⟩
  obtain ⟨next,res⟩ := replace_correct h init old legal new_ exec.project
  exact ⟨_,_,_,next,exec,res,stored_,compose_call paid res.work⟩

end Bordered

end Direct
end DCH.Merger.Physical.PaperReplace
