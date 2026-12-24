module

public import DCH.Merger.HistoricalCredit
public import DCH.Merger.ChosenDispatch
import Mathlib.Tactic

/-! Sum the recorded split, search and ray work of an arbitrary mixture
of historical cell types. Only the old forward cells spend input phase
credit. Their open intervals are pairwise disjoint. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
open scoped Classical
variable {S T U V : Finset Point} {H G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "Ev" => PhaseEvent S T H

def Cell.energy {p q : Old} : Cell table p q → ℕ
  | .forward _ _ a .. => a.cell.energy
  | .reverse .. => 0

def Sites.energy {p q : Old} : Sites table p q → ℕ
  | .done _ => 0
  | .step c s => c.energy+s.energy

def Sites.Covers {p q : Old} (s : Sites table p q) (old : Finset Point) : Prop :=
  ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈old → v.1∈s.cuts

theorem Sites.order_cuts {p q : Old} (s : Sites table p q) (x : ℝ) (mem : x∈s.cuts) : p.point.1<x := by
  induction s with
  | done => cases mem
  | step c s ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · exact c.width
    · exact c.width.trans (ih h)

theorem Sites.separate {p q r : Old} {c : Cell table p q} {s : Sites table q r} {old : Finset Point}
    (cover : (Sites.step c s).Covers old) :
    (∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∉old) ∧ s.Covers old := by
  constructor
  · intro v hv loc mem
    have h := cover v hv ⟨loc.1,loc.2.trans_le s.order⟩ mem
    rcases List.mem_cons.mp h with eq|inTail
    · exact loc.2.ne eq
    · exact loc.2.asymm (s.order_cuts _ inTail)
  · intro v hv loc mem
    have h := cover v hv ⟨c.width.trans loc.1,loc.2⟩ mem
    exact (List.mem_cons.mp h).resolve_left loc.1.ne'

inductive CellCost (W : EdgeWindows S U) : {p q : Old} → {c : Cell table p q} → {a : Updated T U H p} →
    {b : Updated T U H q} → {F : List (SiteBand S T H)} → Step W c a b F → Expenses → List Ev → Prop
  | forward (p q : Old) (cell : Archived table p q) (sound width a b)
      (run : StoredCellRun W cell.cell a b bands) (z : Expenses) (es : List Ev) (ex : CellExpenses W run z)
      (log : DispatchLog W p.point.1 q.point.1 es) (count : z.events≤es.length+1)
      (rays : (es.map (PhaseEvent.work W)).sum=z.rayWork) (recorded : PhaseEvent.selections es⊆siteOrigins bands) :
      CellCost W (.forward p q cell sound width a b run) z es
  | reverse (e f : EdgeEquality S V G) (width prior)
      (a : Updated T U H (.equality e)) (b : Updated T U H (.equality f)) :
      CellCost W (.reverse e f width prior a b) ⟨1,0,0,0,0,0⟩ []

theorem Step.account_with {p q : Old} {c : Cell table p q} {a b F}
    (step : Step (T:=T) (H:=H) (sharpWindows S U) c a b F)
    (model : RoofSite S T U H p.point.1 q.point.1) (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (old : Finset Point) (csp toll : ℕ) (large : 41+2*toll≤csp)
    (none_ : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∉old) :
    ∃ (z : Expenses) (es : List Ev), CellCost (sharpWindows S U) step z es ∧
      DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
      ∀ new : Finset Point, PhaseEvent.selections es ⊆ new →
      z.rounds+z.saved+z.visits+z.rayWork+toll*F.length ≤ c.energy+6*openColumns (UpperChain U) p.point.1 q.point.1+(62+7*toll)+
        intervalWeight S (phaseDrop S V T old new csp) p.point.1 q.point.1 := by
  cases step with
  | forward p q cell sound width a b run =>
    obtain ⟨z,ex,split⟩ := run.expenses model
    obtain ⟨es,log,_,count,rays,recorded⟩ := ex.log_chosen
    refine ⟨z,es,.forward p q cell sound width a b run z es ex log count rays recorded,log,?_⟩
    intro new keep
    have scan := ex.scan_paid sharpWindows_tight
    have geometry := log.work sharpWindows_tight
    have output := ex.outputs
    have pivots := log.pivot_count
    have inversions := inversion_count_le (S:=S) (U:=U) (l:=p.point.1) (r:=q.point.1) es
    have funding := local_bank log model cuts old new csp sound gp dis none_ keep
    let n := (dispatchReserve S U p.point.1 q.point.1 es).card
    have limits : z.events≤n+1 := count.trans (Nat.add_le_add_right pivots 1)
    have outCap : toll*F.length≤(2*toll)*n+7*toll := calc
      _ ≤ toll*(2*(n+1)+5) := Nat.mul_le_mul_left toll (by omega)
      _ = _ := by ring
    have units : 41*n+(2*toll)*n ≤ n*csp := calc
      _ = n*(41+2*toll) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n large
    change n*csp≤_ at funding
    change _≤n at inversions pivots
    unfold endpointColumns at scan
    change _≤cell.cell.energy+_+(62+7*toll)+_
    omega
  | reverse e f width prior a b =>
    exact ⟨_,[],.reverse e f width prior a b,.empty ..,by intro new _; simp [Cell.energy]; omega⟩

theorem Step.account {p q : Old} {c : Cell table p q} {a b F}
    (step : Step (T:=T) (H:=H) (sharpWindows S U) c a b F)
    (model : RoofSite S T U H p.point.1 q.point.1) (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (old : Finset Point) (csp : ℕ) (large : 87≤csp)
    (none_ : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∉old) :
    ∃ (z : Expenses) (es : List Ev), CellCost (sharpWindows S U) step z es ∧
      DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
      ∀ new : Finset Point, PhaseEvent.selections es ⊆ new →
      z.rounds+z.saved+z.visits+z.rayWork+23*F.length ≤ c.energy+6*openColumns (UpperChain U) p.point.1 q.point.1+240+
        intervalWeight S (phaseDrop S V T old new csp) p.point.1 q.point.1 := by
  obtain ⟨z,es,cost,log,bound⟩ := step.account_with model cuts gp dis old csp 23 large none_
  refine ⟨z,es,cost,log,?_⟩
  intro new keep
  have localCost := bound new keep
  omega

inductive Account (W : EdgeWindows S U) : {p q : Old} → {s : Sites table p q} → {a : Updated T U H p} →
    {arr : ColumnArray (UpperChain U)} → {F : List (SiteBand S T H)} → Pass W s a arr F → Expenses → List Ev → Prop
  | done (p : Old) (a : Updated T U H p) (arr : ColumnArray (UpperChain U)) :
      Account W (.done p a arr) ⟨0,0,0,0,0,0⟩ []
  | step {p q r : Old} {c : Cell table p q} {s : Sites table q r}
      (arr : ColumnArray (UpperChain U)) (a : Updated T U H p) (b : Updated T U H q) (compared)
      (first : Step W c a b F) (rest : Pass W s b (arr.align q.point.1).2.1 Back)
      (headCost : CellCost W first j xs) (tailCost : Account W rest k ys) :
      Account W (.step arr a b compared first rest) (j.join k) (xs++ys)

theorem Pass.account_with {p q : Old} {s : Sites table p q} {a arr F}
    (pass : Pass (T:=T) (H:=H) (sharpWindows S U) s a arr F)
    (model : RoofSite S T U H p.point.1 q.point.1) (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (old : Finset Point) (csp toll : ℕ) (large : 41+2*toll≤csp)
    (covers : s.Covers old) :
    ∃ (z : Expenses) (es : List Ev), Account (sharpWindows S U) pass z es ∧
      DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
      ∀ new : Finset Point, PhaseEvent.selections es ⊆ new →
      z.rounds+z.saved+z.visits+z.rayWork+toll*F.length ≤ s.energy+6*openColumns (UpperChain U) p.point.1 q.point.1+(62+7*toll)*s.cuts.length+
        intervalWeight S (phaseDrop S V T old new csp) p.point.1 q.point.1 := by
  induction pass with
  | done => exact ⟨_,[],.done ..,.empty ..,by simp⟩
  | @step F G p q r cell tail arr a b compared first rest ih =>
    obtain ⟨c,head,g,log,pay⟩ := first.account_with (model.restrict le_rfl tail.order) cuts gp dis old csp toll large (Sites.separate covers).1
    obtain ⟨d,back,h,log',pay'⟩ := ih (model.restrict cell.width.le le_rfl) (Sites.separate covers).2
    refine ⟨_,_,.step arr a b compared first rest g h,log.join log' cell.width.le tail.order,?_⟩
    intro new keep
    have sub : PhaseEvent.selections head∪PhaseEvent.selections back ⊆new := by
      simpa only [PhaseEvent.selections,List.filterMap_append,List.toFinset_append] using keep
    have left := pay new (Finset.union_subset_iff.mp sub).1
    have right := pay' new (Finset.union_subset_iff.mp sub).2
    have weights := weight_split S (phaseDrop S V T old new csp) cell.width.le tail.order
    have cols := column_split (UpperChain U) cell.width.le tail.order
    simp only [Expenses.join,Sites.energy,Sites.cuts,List.length_cons,List.length_append]
    simp only [Nat.mul_add,Nat.mul_succ]
    omega

theorem Pass.account {p q : Old} {s : Sites table p q} {a arr F}
    (pass : Pass (T:=T) (H:=H) (sharpWindows S U) s a arr F)
    (model : RoofSite S T U H p.point.1 q.point.1) (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) (old : Finset Point) (csp : ℕ) (large : 87≤csp)
    (covers : s.Covers old) :
    ∃ (z : Expenses) (es : List Ev), Account (sharpWindows S U) pass z es ∧
      DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
      ∀ new : Finset Point, PhaseEvent.selections es ⊆ new →
      z.rounds+z.saved+z.visits+z.rayWork+23*F.length ≤ s.energy+6*openColumns (UpperChain U) p.point.1 q.point.1+240*s.cuts.length+
        intervalWeight S (phaseDrop S V T old new csp) p.point.1 q.point.1 := by
  obtain ⟨z,es,cost,log,bound⟩ := pass.account_with model cuts gp dis old csp 23 large covers
  refine ⟨z,es,cost,log,?_⟩
  intro new keep
  have localCost := bound new keep
  omega

end DCH.Merger.Historical
