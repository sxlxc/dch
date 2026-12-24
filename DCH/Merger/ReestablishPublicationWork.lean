module

public import DCH.Merger.ReestablishWindowImage
public import DCH.Merger.HistoricalExpenses
public import DCH.Merger.ReestablishEventCount

/-! Pay for every site row visited or produced by an interval publication
from the two searches of each realized Phase-I event. The account is for
the same pass whose output is spliced into the resident archive. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Overlay
variable {S V T U : Finset Point} {G H : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "E" => PhaseEvent S T H

theorem Account.output_volume {p q : Old} {s : Sites table p q}
    {a arr F z es} {W : EdgeWindows S U} {pass : Pass (T:=T) (H:=H) W s a arr F}
    (account : Account W pass z es) : F.length≤z.rayWork+7*s.cuts.length := by
  induction account with
  | done => exact Nat.le_refl 0
  | step _ _ _ _ _ _ head _ ih =>
    cases head with
    | forward p q cell sound width a b run z es expenses log count rays recorded =>
      have size := expenses.outputs
      have work := (measured_events _ _ log.realized).trans_eq rays
      simp only [List.length_append,Sites.cuts,List.length_cons,Expenses.join] at ih ⊢
      omega
    | reverse =>
      simp only [List.length_append,List.length_cons,List.length_nil,Sites.cuts,Expenses.join,Nat.zero_add]
      omega

theorem ArchivePatch.publication_volume {a b p q : Old} {ss : Sites table a b} {s : ss.Local p q}
    {a' b' : SiteEnd S T G} {next : Sites table a' b'} {arr u raw z es}
    {pass : Pass (T:=T) (H:=G) (sharpWindows S (discretize T G)) s.live u arr raw}
    (patch : ArchivePatch s next raw.length) (account : Account _ pass z es) (short : s.live.cuts.length≤24) :
    patch.old.localPart.live.records.length≤26 ∧ patch.window.live.records.length≤z.rayWork+170 := by
  have one {c d : Old} (m : Margin c d) : (m.sites table).records.length≤1 := by cases m <;> simp [Margin.sites,Sites.records]
  have l := one patch.old.left
  have r := one patch.old.right
  have built := patch.count
  have emitted := account.output_volume
  simp only [Expanded.localPart,Sites.append_records,List.length_append,s.live.record_count]
  omega

/-- A constant instruction charge per visited or emitted row is absorbed by
scaling the same archive potential on both sides of the phase estimate. -/
structure PublicationBudget (retired emitted work bank limit : ℕ) : Prop where
  phases : work+bank≤limit
  withRows (retireCost emitCost : ℕ) :
    work+retireCost*retired+emitCost*emitted+(emitCost+1)*bank ≤
      (emitCost+1)*limit+26*retireCost+170*emitCost

theorem publication_budget {retired emitted work bank limit : ℕ} (old : retired≤26)
    (new_ : emitted≤work+170) (base : work+bank≤limit) :
    PublicationBudget retired emitted work bank limit := by
  refine ⟨base,fun retireCost emitCost => ?_⟩
  have left := Nat.mul_le_mul_left retireCost old
  have right := Nat.mul_le_mul_left emitCost new_
  have total := Nat.mul_le_mul_left (emitCost+1) base
  rw [Nat.mul_add] at right
  rw [Nat.mul_add,Nat.add_mul,Nat.one_mul] at total
  rw [Nat.mul_comm retireCost 26] at left
  rw [Nat.mul_comm emitCost 170] at right
  omega

end DCH.Merger.Historical
