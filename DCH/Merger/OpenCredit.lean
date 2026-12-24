module

public import DCH.Merger.RestoredRepair
public import DCH.Splitter.OneSided
import Mathlib.Tactic

/-! Reopening an equality-adjacent terminal site restores its open
slice in full. Its single-color search spends exactly one round, so no
saved search credit is lost on restoring that representation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H

def OpenStart (s : PayloadState S) (p q : End) := p.redExit=none ∨ q.blueExit=none → s.state=State.start s.old

theorem PayloadQuery.open_rounds {s : PayloadState S} {p q : End} (f : PayloadQuery s p q) (start : s.state=State.start s.old)
    (one : p.redExit=none ∨ q.blueExit=none) : f.answer.2=1 := by
  have extreme : f.colors.redEnd.val=0 ∨ f.colors.beforeBlue.val=s.rows.size := by
    rcases one with red|blue
    · left
      by_contra! ne
      have n := f.colors.redEnd.isLt
      have hi : 0<s.rows.size := by omega
      have r := congrArg Prod.fst (f.bits 0 hi)
      rw [red] at r
      simp [SiteInput.test,ProtectedColoring.inspect] at r
      exact ne (by rw [r]; rfl)
    · right
      have n := f.colors.beforeBlue.isLt
      by_contra! ne
      have hi : s.rows.size-1<s.rows.size := by omega
      have b := congrArg Prod.snd (f.bits (s.rows.size-1) hi)
      rw [blue] at b
      simp [SiteInput.test,ProtectedColoring.inspect] at b
      omega
  let chk := s.rows.oracle (fun v => v.test p.redExit q.blueExit) f.colors f.bits
  have eq : s.state.shrink f.change=State.start f.colors := by rw [start]; rfl
  have bound := start_rounds chk extreme
  unfold answer Slice.query
  rw [eq]
  dsimp only
  split <;> exact bound

def StoredBand.openCredit : StoredBand S T H → ℕ
  | .normal (.selected _) (.selected _) s => s.credit
  | .normal _ _ s => sliceCredit s.rows
  | .inverted .. => 0

theorem PayloadRun.open_credits {W : EdgeWindows S U} {p q : End} {s bs n}
    (run : PayloadRun W p q s bs n) (start : OpenStart s p q) :
    bs.map StoredBand.openCredit=bs.map StoredBand.credit := by
  induction run with
  | zero => rfl
  | @suspend s p q f a ord rows =>
    have pay (one : p.redExit=none ∨ q.blueExit=none) : a.saved.credit=sliceCredit a.saved.rows := by
      have round := f.open_rounds (start one) one
      have raw := s.rows.query_charge s.state f.change (fun v => v.test p.redExit q.blueExit) f.bits
      dsimp only at raw
      have observed := a.observed
      unfold PayloadQuery.answer at observed round
      rw [observed] at raw
      dsimp only at raw
      have initial : s.state.moves=0 := by rw [start one]; rfl
      rw [round,initial] at raw
      have zero : a.later.moves=0 := by omega
      change sliceCredit s.rows-searchSpent a.later.moves=sliceCredit s.rows
      rw [zero]
      rfl
    cases p <;> cases q
    · rfl
    · exact congrArg (fun v => [v]) (pay (.inr rfl)).symm
    · exact congrArg (fun v => [v]) (pay (.inl rfl)).symm
    · exact congrArg (fun v => [v]) (pay (.inl rfl)).symm
  | select _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [List.map_append,ih₁ (fun _ => rfl),ih₂ (fun _ => rfl)]
  | invert _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [List.map_append,List.map_cons,ih₁ (fun _ => rfl),ih₂ (fun _ => rfl)]
    rfl

theorem Archived.cell_energy {tab : CandidateTable S} {p q : End} (a : Archived tab p q) :
    a.cell.energy=(StoredBand.normal p q a.saved).openCredit := by
  cases p <;> cases q <;> rfl

end DCH.Merger
