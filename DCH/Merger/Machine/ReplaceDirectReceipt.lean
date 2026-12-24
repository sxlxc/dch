module

public import DCH.Merger.Machine.ReplaceDirectBorderWalk
public import DCH.Merger.TieGuard

import Mathlib.Tactic

/-! Recover the address receipt already produced by the charged input loader. It includes cells which are initially hidden. Payload attachment can therefore use the loader's own addresses. -/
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

def Active.bases (w : Active I) := basesOf w.source.A w.source.B

variable {X : Finset Point} {a : Model I d X} {w : Active I} {U : Inputs}

theorem Model.Step.receipt {ans : CallResult (Model U d X)}
    (step : a.Step (a.loc p) L reuse csp ans) (ok : a.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (gone : p∉L) :
    (basesOf a.source.A a.source.B).update (basesOf ans.state.source.A ans.state.source.B) I d p
      (marshalling a.source.heap d L reuse) := by
  cases step with
  | keep same =>
    rw [ok.test legal] at same
    exact absurd (of_decide_eq_true same) gone
  | @splice q l r after_ pivot _ _ run =>
    have found := (ok.read p (Tie.visible_point legal.exposed)).1
    have same := Option.some.inj (pivot.symm.trans found)
    subst q
    exact (run.correct ok legal gp gp' ex ex').bases

theorem Replace.receipt {ans : CallResult (Active U)}
    (run : Replace w d (w.loc p) L reuse csp ans) (ok : w.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (gone : p∉L) :
    w.bases.update ans.state.bases I d p (marshalling w.source.heap d L reuse) := by
  cases run with
  | run select step =>
    obtain ⟨valid,heap,loc,_,_⟩ := select.correct ok
    rw [←loc] at step
    unfold Active.bases
    rw [←heap]
    exact step.receipt valid legal gp gp' ex ex' gone

theorem Active.Valid.base_record (ok : w.Valid) (m : p∈I.side d) :
    ∃row,w.source.heap.lookup (w.bases d p)=some row ∧ row 0=.scalar p.1 ∧ row 1=.scalar p.2 := by
  obtain ⟨_,state⟩ := (show w.model.Valid from ok).bridge.ready
  obtain ⟨q,hq,rfl⟩ := state.find m
  obtain ⟨e,he,oc,_,_⟩ := state.members hq
  obtain ⟨_,hand⟩ := (state.refs e he).1
  have addr : w.bases d q.point=q.base := state.base_id hq
  rw [addr]
  exact (hand.rows d q oc).2.2

theorem Active.Valid.base_injective (ok : w.Valid) {e : Bool} {q : Point} (m : p∈I.side d)
    (n : q∈I.side e) (same : w.bases d p=w.bases e q) : p=q := by
  obtain ⟨r,hr,x,y⟩ := ok.base_record m
  obtain ⟨t,ht,a,b⟩ := ok.base_record n
  rw [same,ht] at hr
  obtain rfl := Option.some.inj hr
  exact Prod.ext (Word.scalar.inj (x.symm.trans a)) (Word.scalar.inj (y.symm.trans b))

end Direct

end DCH.Merger.Physical.PaperReplace
