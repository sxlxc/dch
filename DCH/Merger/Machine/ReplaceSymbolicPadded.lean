module

public import DCH.Merger.Machine.ReplaceSymbolicCharge

import Mathlib.Tactic

/-! The guard adapter preserves the actual input heap and handle. Apply the measured bridge execution to a call on either real source. -/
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


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}
namespace Online.Search
open Tie (Payload)
variable {s : Setting} {D : Finset Payload} {j : Journal}
  {X : Finset Point} {w : Model I d X} {a : Active I} {img : SourceImage Y}
  {reuse : Point → Option ℕ} {csp : ℕ}

open PaperReplace.Extended (Domain)

def rawCredit {f : Rim.Frame} (w : Bordered.State f) := credit (f.pad w.inputs)

def charged (s : Setting) (w : Bordered.State s.inner) (d : Bool) (id : ℕ) (L : List Point)
    (out : CallResult (Bordered.State s.inner)) (k : ℕ) :=
  ∃p,(w.store.read id).ret=some p ∧ out.state.inputs=w.inputs.replace d p L ∧
    Measured s (s.inner.pad w.inputs) d p out.state.store.source k

theorem padded {b : Bordered.State s.inner} {loc : LocatorTable}
    {out : CallResult (Bordered.State s.inner)}
    (ok : Good s D) (scope : D⊆palette s.domain) (sub : (s.inner.pad (I.replace d p L)).points⊆D.image (point s))
    (old : Domain s.code.domain I) (new_ : Domain s.code.domain (J))
    (legal : LegalReplace I d p L) (gone : p∉L) (valid : Bordered.rep b I loc)
    (run : (Bordered.ops s.inner).replace b d (loc.locate p) L out) :
    (∃k,charged s b d (loc.locate p) L out k) ∧ ∀k,charged s b d (loc.locate p) L out k →
      k+rawCredit out.state≤rawCredit b+editRate*(1+L.length) := by
  have read := (Bordered.read valid p (Tie.visible_point legal.exposed)).1
  obtain ⟨rfl,ready_,rfl⟩ := valid
  obtain ⟨Y,raw,trace,rfl⟩ := run
  have step := s.cover.commute old.within legal.present L
  have edit := s.cover.edit old.within new_.within legal
  have bef := old.geometry s.cover
  have aft := new_.geometry s.cover
  have eq := (Direct.Replace.correct trace ready_ edit bef.1
    (step.symm ▸ aft.1) bef.2 (step.symm ▸ aft.2)).1
  have same := Bordered.injective s.inner (eq.trans step)
  subst Y
  have healthy := (show b.store.model.Valid from ready_).legal
  have absent := absent_pivot healthy edit bef.2 gone
  rw [step] at absent
  constructor
  · obtain ⟨j,log,data⟩ := logged_replace trace ready_ edit bef.2 gone
    obtain ⟨k,hit⟩ := log.measure data ok scope sub aft.1 healthy edit absent bef.1 bef.2 aft.2 step.symm
    exact ⟨k,p,read,rfl,hit⟩
  · rintro k ⟨q,hq,_,work⟩
    change (b.store.read (b.store.loc p)).ret=some p at read
    obtain rfl := Option.some.inj (hq.symm.trans read)
    exact work.price healthy edit absent bef.1 aft.1 bef.2 aft.2 step.symm

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
