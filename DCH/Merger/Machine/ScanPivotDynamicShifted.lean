module

public import DCH.Merger.Machine.ScanPivotDynamicSituated
public import DCH.Splitter.ProbeDynamicSpecial
import Mathlib.Tactic

/-! Resuming a joined splitter preserves the last finger. Refreshing the header only needs the last digit of the enlarged left tower. The residual special-query account pays for all transfers, including empty packets. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open OracleArray.ProbeTree.Junction
open Dynamic

variable {A : Type} {z y : Joined A} {t : Tape A} {test : A → Bool × Bool}
  {h : OracleArray.ProbeTree.Junction.Input A} {a b k : ℕ}

theorem moved_right (go : Special z t test h a b (.pause y) k) (bill : k+y.saved≤z.saved+55) :
    y.stop=z.stop ∧ y.fresh.length≤z.fresh.length ∧
      k+(64*(y.stop-y.start)+28+y.saved)≤64*(z.stop-z.start)+28+z.saved+55 := by
  cases go with
  | @pause m _ =>
    obtain ⟨seq,_⟩ := append_spec z.left (z.fresh.take m)
    simp only [transfer,Joined.start,Joined.stop,Joined.saved,seq,List.length_append,
      List.length_take,List.length_drop]
    simp only [transfer,Joined.saved,List.length_drop] at bill
    omega

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
