module

public import DCH.Merger.ReportCredit
public import DCH.Merger.Machine.ScanPivotJoinCalls
public import DCH.Merger.Machine.ReplaceDirectBorderEdit
public import DCH.Merger.Machine.ReplaceAugmentMeter
public import DCH.Splitter.ProbeJoinItems
import Mathlib.Tactic

/-! Keep the activation credits in the public padded transition. The returned locator and splice belong to the original direct call. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open PaperReplace.Extended (Domain)

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point} {f : Rim.Frame} {R : Finset Point}
  {w : Bordered.State f} {loc : LocatorTable} {r : CallResult (Bordered.State f)}
local notation "J" => I.replace d p L

def Traced (w : Bordered.State f) (d : Bool) (id : ℕ) (L : List Point)
    (out : CallResult (Bordered.State f)) :=
  ∃p Y raw,(w.store.read id).ret=some p ∧ w.store.loc p=id ∧ p∉L ∧
    Replace w.store d id L (fun _ => none) 125 raw ∧ out=Bordered.finish (f:=f) Y raw ∧
    Invoice w.store d p L (fun _ => none) 125 raw

theorem border (h : f.Suitable R) (ok : Bordered.rep w I loc) (old : Domain R I)
    (legal : LegalReplace I d p L) (new_ : Domain R (J)) (gone : p∉L)
    (run : (Bordered.ops f).replace w d (loc.locate p) L r) :
    Traced w d (loc.locate p) L r ∧
      6000*r.time+charge w.store d+6000*Bordered.potential r.state ≤
        6000*Bordered.potential w+6000*callRate 125*(1+L.length+r.output.length) := by
  have read := (Bordered.read ok p (Tie.visible_point legal.exposed)).1
  obtain ⟨rfl,ready,rfl⟩ := ok
  obtain ⟨Y,raw,trace,rfl⟩ := run
  have step := h.commute old.within legal.present L
  have geo := new_.geometry h
  rw [←step] at geo
  have bill := invoice trace ready (h.edit old.within new_.within legal)
    (old.geometry h).1 geo.1 (old.geometry h).2 geo.2
  exact ⟨⟨p,Y,raw,read,rfl,gone,trace,rfl,bill⟩,bill.bound⟩

end DCH.Merger.Physical.PaperReplace.Direct.Junction
