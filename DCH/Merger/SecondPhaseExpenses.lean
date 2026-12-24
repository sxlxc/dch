module

public import DCH.Merger.HistoricalPaid
import Mathlib.Tactic

/-! Count the actual second-phase refinements, including their splitter
operations, stored potentials and traversed ray windows. Only columns in
the fused reverse streaks enter the right side of the bound. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "Ev" => PhaseEvent T S K

theorem SliceRows.size_columns {p q : Point} {s : Slice (SiteInput T)} (rows : SliceRows p q s) :
    s.size≤closedColumns (UpperChain T) p.1 q.1 := by
  let xs := s.items.map SiteInput.p
  have sort : xs.Pairwise (fun a b => a.1<b.1) := List.pairwise_map.mpr rows.ordered
  have nd : xs.Nodup := sort.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  rw [closedColumns,List.countP_eq_length_filter,←Slice.length_items,←List.length_map (f:=SiteInput.p)]
  apply SpliceView.list_size nd
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact List.mem_filter.mpr ⟨mem_upperChain.mpr v.ray.vertex,decide_eq_true (rows.contained v hv)⟩

theorem DispatchLog.pivots_columns {W : EdgeWindows T V} {l r : ℝ} {es : List Ev} (log : DispatchLog W l r es) :
    es.length≤openColumns (UpperChain T) l r := by
  let xs := es.map fun e => e.pivot.p
  have sort : xs.Pairwise (fun a b => a.1<b.1) := List.pairwise_map.mpr log.pivots
  have nd : xs.Nodup := sort.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  rw [openColumns,List.countP_eq_length_filter,←List.length_map (f:=fun e : Ev => e.pivot.p)]
  apply SpliceView.list_size nd
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact List.mem_filter.mpr ⟨mem_upperChain.mpr v.pivot.ray.vertex,decide_eq_true (log.inside _ hv)⟩

def SiteBand.reverseColumns (L : List Point) : SiteBand S T H → ℕ
  | .reversed a b => openColumns L a.column b.column
  | .ordinary _ => 0

inductive SecondStepCosts (w : EdgeWindows T V) {t : CandidateTable T} :
    {arr : ColumnArray (UpperChain T)} → {b : SiteBand S T H} → {next : ColumnArray (UpperChain T)} →
    {output : List (CertifiedPiece S T H K)} → {lookup : ℕ} → StoredSecondStep w t arr b next output lookup → ℕ → Prop
  | forward (arr : ColumnArray (UpperChain T)) (p q : SiteEnd S T H) (witness) : SecondStepCosts w (.forward arr p q witness) 1
  | backward (arr : ColumnArray (UpperChain T)) (e f : EdgeEquality S T H) (a b : EdgeEquality T S K) (left right width lo hi sites)
      (run : PayloadRun w (.equality a) (.equality b) (.fresh (t.interval arr e.point f.point).handle) bs n)
      (saved all) (es : List Ev)
      (recorded : RecordedEvents w (.equality a) (.equality b) (.fresh (t.interval arr e.point f.point).handle) es)
      (ordered : EventList w (.equality a) (.equality b) es) (production : recorded.Production bs n) :
      SecondStepCosts w (.backward arr e f a b left right width lo hi sites run saved all)
        (n+(bs.map StoredBand.credit).sum+(es.map (PhaseEvent.work w)).sum)

theorem StoredSecondStep.full_cost {t : CandidateTable T} {arr b next out lookup}
    (step : StoredSecondStep (S:=S) (H:=H) (K:=K) (sharpWindows T V) t arr b next out lookup)
    (model : RoofSite T S V K b.lo b.hi) :
    ∃ effort, SecondStepCosts (sharpWindows T V) step effort ∧
      effort ≤ 2*b.reverseColumns (UpperChain V)+44*b.reverseColumns (UpperChain T)+19 := by
  cases step with
  | forward => exact ⟨1,.forward ..,by simp [SiteBand.reverseColumns]⟩
  | backward arr e f a b left right width lo hi sites run saved all =>
    have localModel : RoofSite T S V K (SiteEnd.equality a).point.1 (SiteEnd.equality b).point.1 := by
      simpa only [SiteEnd.point,left,right] using (show RoofSite T S V K e.point.1 f.point.1 from model)
    obtain ⟨es,records,ordered,_,paid,wired⟩ := run.recordedAccountWired localModel
    refine ⟨_,.backward arr e f a b left right width lo hi sites run saved all es records ordered wired,?_⟩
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

inductive SecondCosts (w : EdgeWindows T V) {t : CandidateTable T} :
    {arr : ColumnArray (UpperChain T)} → {F : List (SiteBand S T H)} → {last : ColumnArray (UpperChain T)} →
    {output : List (List (CertifiedPiece S T H K))} → {lookup : ℕ} → StoredSecond w t arr F last output lookup → ℕ → Prop
  | done (arr : ColumnArray (UpperChain T)) : SecondCosts w (.done arr) 0
  | step {arr next last : ColumnArray (UpperChain T)} {b : SiteBand S T H} {F : List (SiteBand S T H)}
      (first : StoredSecondStep w t arr b next output n) (rest : StoredSecond w t next F last later m)
      (front : SecondStepCosts w first f) (back : SecondCosts w rest g) : SecondCosts w (.step first rest) (f+g)

theorem StoredSecond.full_cost {t : CandidateTable T} {arr F last out lookup}
    (run : StoredSecond (S:=S) (H:=H) (K:=K) (sharpWindows T V) t arr F last out lookup)
    (models : ∀ b∈F, RoofSite T S V K b.lo b.hi) :
    ∃ effort, SecondCosts (sharpWindows T V) run effort ∧
      effort≤2*(F.map (SiteBand.reverseColumns (UpperChain V))).sum+44*(F.map (SiteBand.reverseColumns (UpperChain T))).sum+19*F.length := by
  induction run with
  | done => exact ⟨0,.done _,by simp⟩
  | step first rest ih =>
    obtain ⟨f,front,paid⟩ := first.full_cost (models _ List.mem_cons_self)
    obtain ⟨g,back,paid'⟩ := ih (fun z h => models z (List.mem_cons_of_mem _ h))
    exact ⟨_,.step first rest front back,by simp only [List.map_cons,List.sum_cons,List.length_cons]; omega⟩

end DCH.Merger
