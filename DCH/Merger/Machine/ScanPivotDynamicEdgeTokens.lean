module

public import DCH.Merger.ReverseWingRead
import Mathlib.Tactic

/-! The retained token chain determines whether the outward end of a resumed cell is an equality. This includes empty retained wings. On an inward selected pair the initial query is exactly the previously suspended one. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open ReverseWing
variable {S T V : Finset Point} {K : Finset Shortcut} {source : CandidateTable V}
  {dest : CandidateTable T} {a b : SiteEnd V S K} {p q : SiteEnd T S K}
  {head : HeldSites source a b} {front : HeldSites dest p q}

theorem at_tail (same : tokens front=tokens head)
    (first : (signal a).crossing=(signal p).crossing) :
    (signal b).crossing=(signal q).crossing := by
  induction head generalizing p q with
  | done => cases front with | done => exact first | step => contradiction
  | step c tail ih =>
    cases front with
    | done => contradiction
    | step c' next =>
      obtain ⟨key,rest⟩ := List.cons.inj same
      exact ih rest (congrArg (fun s : SearchSlot => s.2.2.2.2.crossing) key.symm)

theorem at_head (same : tokens front=tokens head)
    (last : (signal b).crossing=(signal q).crossing) :
    (signal a).crossing=(signal p).crossing := by
  cases head with
  | done => cases front with | done => exact last | step => contradiction
  | step c tail =>
    cases front with
    | done => contradiction
    | step c' next =>
      obtain ⟨key,_⟩ := List.cons.inj same
      exact congrArg (fun s : SearchSlot => s.2.2.2.1.crossing) key.symm

theorem anchored_query {sl : Slice (SiteInput T)} {s : PayloadState V} {t : PayloadState T}
    (start : ReusesSearch a b s sl t) :
    (((signal a).crossing=true ∨ (signal b).crossing=true) ∧ t=.fresh sl) ∨
    ((signal a).crossing=false ∧ (signal b).crossing=false ∧ numericToken t=numericToken s) := by
  cases a <;> cases b
  · obtain ⟨eq,go⟩ := start
    exact .inr ⟨rfl,rfl,by rw [go];exact searchCast_token eq _ _⟩
  all_goals exact .inl ⟨by simp [signal],start⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
