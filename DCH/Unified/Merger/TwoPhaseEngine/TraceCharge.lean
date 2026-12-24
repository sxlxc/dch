module
public import DCH.Unified.Merger.TwoPhaseEngine.RecordedCharge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


namespace Second
open OracleArray ArchiveWindow Fusion
variable {S T V : Finset Point} {H L : Finset Shortcut} {t : CandidateTable T}
    {arr last : ColumnArray (UpperChain T)} {n k : ℕ} {F : List (SiteBand S T H)}
    {pieces : List (List (CertifiedPiece S T H L))}

theorem step_charge {band : SiteBand S T H} {out : List (CertifiedPiece S T H L)}
    {step : StoredSecondStep (sharpWindows T V) t arr band last out k}
    (cost : SecondStepCosts (sharpWindows T V) step n) :
    n ≤ 2*band.reverseColumns (UpperChain V) + 44*band.reverseColumns (UpperChain T) + 19 := by
  cases cost with
  | forward => simp [SiteBand.reverseColumns]
  | backward arr e f a b left right width lo hi sites run saved all es log ordered built =>
    have paid := recorded_charge built.output
    have geom := ordered.dispatchLog.work sharpWindows_tight
    have pcount := ordered.dispatchLog.pivots_columns
    simp only [SiteEnd.point,left,right] at geom pcount
    have size := (t.interval_correct arr e.point f.point width.le lo hi).size_columns
    have credit := sliceCredit_upper (t.interval arr e.point f.point).handle
    have closed := closed_open_columns (UpperChain T) (upperChain_increasing T) e.point.1 f.point.1
    have inv : invertedColumns T V e.point.1 f.point.1≤openColumns (UpperChain T) e.point.1 f.point.1 := by
      apply List.countP_mono_left
      simp only [decide_eq_true_eq]; exact fun _ _ h => h.1
    simp only [PayloadState.fresh_credit] at paid
    change _≤2*openColumns (UpperChain V) e.point.1 f.point.1+44*openColumns (UpperChain T) e.point.1 f.point.1+19
    omega

theorem exact_charge {run : StoredSecond (sharpWindows T V) t arr F last pieces k}
    (cost : SecondCosts (sharpWindows T V) run n) :
    n ≤ 2*(F.map (SiteBand.reverseColumns (UpperChain V))).sum +
      44*(F.map (SiteBand.reverseColumns (UpperChain T))).sum + 19*F.length := by
  induction cost with
  | done => simp
  | step _ _ front _ ih =>
    have charge := step_charge front
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- The source search uses the edited table. The independent ray charge
counts the discretized stationary roof in the same fused intervals. -/
theorem trace_charge (a : Slab τ scan) (plan : a.window.Plan 125) :
    let bs := interiorBands plan.raw
    let roof := discretize ((painted τ J G).side (!b)).toFinset (scan.x.family τ (!b))
    let source := ((painted τ J G).side b).toFinset
    plan.steps + plan.core.energy ≤ 2*(bs.map (SiteBand.reverseColumns (UpperChain roof))).sum +
      44*reverseSize source bs + 19*bs.length ∧ reverseSize source bs ≤ xs.length+2 := by
  rw [plan.spent]
  exact ⟨exact_charge plan.costs,volume_bound a plan⟩

end Second

end DCH.Unified.Merger.TwoPhaseEngine
