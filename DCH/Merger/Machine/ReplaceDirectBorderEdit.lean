module

public import DCH.Merger.Machine.ReplaceDirectBorderStart

import Mathlib.Tactic

/-! One replacement from a public locator to the next represented state. Boundary points disappear from the report by equality, so no traversal is required on return. -/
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


namespace Direct.Bordered
open Seeding Rim
open PaperReplace.Extended (Domain within_pad lift_bound)
open PaperReplace.Extended.Adapter
variable {f : Rim.Frame} {R : Finset Point} {Y : Inputs}
local notation "A" => Rim.Frame.pad f I
local notation "B" => Rim.Frame.pad f (I.replace d p L)
local notation "N" => I.left.length+I.right.length

variable {w : State f} {loc : LocatorTable} {r : CallResult (State f)}
local notation "call_" => Operations.replace (ops f) w d (LocatorTable.locate loc p) L

theorem replace_total (h : f.Suitable R) (ok : rep w I loc) (old : Domain R I)
    (legal : LegalReplace I d p L) (new_ : Domain R (J)) :
    ∃r,call_ r := by
  obtain ⟨rfl,ready,rfl⟩ := ok
  have step := h.commute old.within legal.present L
  have geo := new_.geometry h
  rw [←step] at geo
  have policy : ∀q∈L,∀i,(none : Option ℕ)=some i →
      (basesOf w.store.source.A w.store.source.B).owns (f.pad w.inputs) q i :=
    fun _ _ _ e => nomatch e
  have actual := ready.total (h.edit old.within new_.within legal)
    (old.geometry h).1 geo.1 (old.geometry h).2 geo.2 (old.inside h legal.present L)
    (reuse:=fun _ => none) policy (le_refl 125)
  rw [step] at actual
  obtain ⟨raw,run⟩ := actual
  exact ⟨_,_,raw,run,rfl⟩

structure Returned (w : State f) (I Y : Inputs) (loc : LocatorTable) (L : List Point)
    (r : CallResult (State f)) (next : LocatorTable) : Prop where
  valid : rep r.state Y next
  ordered : r.output=(I.report Y).map next.locate
  readout : r.output.map ((ops f).read r.state)=(I.report Y).map some
  stable : ∀q∈I.points,q∈Y.points → next.locate q=loc.locate q
  work : r.time+potential r.state≤potential w+rate*(1+L.length+r.output.length)
  peak : r.peak≤rate*(1+I.left.length+I.right.length+L.length)
  resident : (ops f).space r.state≤rate*(1+Y.left.length+Y.right.length)

theorem replace_correct (h : f.Suitable R) (ok : rep w I loc) (old : Domain R I)
    (legal : LegalReplace I d p L) (new_ : Domain R (J)) (run : call_ r) :
    ∃next,Returned w I (J) loc L r next := by
  obtain ⟨rfl,ready,rfl⟩ := ok
  obtain ⟨Y,raw,trace,rfl⟩ := run
  have step := h.commute old.within legal.present L
  have geo := new_.geometry h
  rw [←step] at geo
  obtain ⟨eq,done⟩ := Direct.Replace.correct trace ready (h.edit old.within new_.within legal)
    (old.geometry h).1 geo.1 (old.geometry h).2 geo.2
  have update := injective f (eq.trans step)
  subst Y
  have valid : rep (finish (f:=f) _ raw).state _ raw.state.locators := ⟨rfl,done.valid,rfl⟩
  have output := done.report
  rw [h.report old.within new_.within] at output
  refine ⟨raw.state.locators,valid,output,?_,fun q m n =>
    done.preserved q (within_pad f m) (within_pad f n),?_,?_,?_⟩
  · change raw.output.map _=_
    rw [output,List.map_map]
    exact List.map_congr_left (fun _ m => (locators valid).2 _ (List.mem_filter.mp m).1)
  · exact done.work.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ bounds.2.1) _)
  · apply done.scratch.trans
    refine le_trans ?_ (Nat.mul_le_mul_right _ bounds.2.2.1)
    rw [Nat.mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    obtain ⟨a,b⟩ := f.length w.inputs
    omega
  · exact (live valid).trans (Nat.mul_le_mul_right _ bounds.2.2.2)

theorem replace (h : f.Suitable R) (ok : rep w I loc) (old : Domain R I)
    (legal : LegalReplace I d p L) (new_ : Domain R (J)) :
    ∃r,call_ r ∧ ∃next,Returned w I (J) loc L r next := by
  obtain ⟨r,run⟩ := replace_total h ok old legal new_
  exact ⟨r,run,replace_correct h ok old legal new_ run⟩

end Direct.Bordered

end DCH.Merger.Physical.PaperReplace
