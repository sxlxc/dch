module

public import DCH.IntervalTree.TwoSided
import Mathlib.Tactic

/-! Empty indexes carry no attaining line. Maintain a constant-time empty
flag at the root so the outer query returns the unbounded feasible interval
on an empty input without invoking either secondary oracle. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Set Envelope Cslib.Algorithms.Lean

def fullQuery (emptyFlag : Bool) (f r : Index) (sv : SecondaryVertical) (sd : SecondaryQuery)
    (q : Point) : TimeM ℕ IntervalAnswer := do
  TimeM.tick 1
  if emptyFlag then pure (.interval none none) else queryInterval f r sv sd q

theorem fullQuery_correct (S : Finset Point) (emptyFlag : Bool) (flag : emptyFlag = true ↔ S = ∅)
    (forward reverse : Index) (ord : forward.Ordered S univ) (cov : S.Nonempty → forward.Covers S ∅ univ)
    (ord' : reverse.Ordered (S.image reflectSlope) univ)
    (cov' : S.Nonempty → reverse.Covers (S.image reflectSlope) ∅ univ) (sv : SecondaryVertical)
    (sd : SecondaryQuery) (q : Point) :
    let ans := (fullQuery emptyFlag forward reverse sv sd q).ret
    ans.region q = activity S q ∧ (ans = .empty ↔ activity S q = ∅) := by
  cases emptyFlag with
  | true =>
    obtain rfl := flag.mp rfl
    simp [fullQuery,IntervalAnswer.region,upper,activity]
  | false =>
    have hn := Finset.nonempty_iff_ne_empty.mpr (fun e => Bool.noConfusion (flag.mpr e))
    simpa [fullQuery] using queryInterval_correct forward reverse ord (cov hn) ord' (cov' hn) sv sd q

theorem fullQuery_cost (emptyFlag : Bool) (f r : Index) (sv : SecondaryVertical) (sd : SecondaryQuery)
    (q : Point) (V D : ℕ) (fv : ∀ x, f.Fits (fun B => (sv.query B x).time ≤ V))
    (fd : f.Fits (fun B => (sd.query B q).time ≤ D))
    (rd : r.Fits (fun B => (sd.query B (reflectSlope q)).time ≤ D)) :
    (fullQuery emptyFlag f r sv sd q).time ≤ f.queryBudget D + r.queryBudget D + f.queryBudget V + 3 := by
  have h := queryInterval_cost f r sv sd q V D fv fd rd
  cases emptyFlag with
  | false => simp [fullQuery]; omega
  | true => simp [fullQuery]

end DCH.IntervalTree
