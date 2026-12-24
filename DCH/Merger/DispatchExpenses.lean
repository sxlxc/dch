module

public import DCH.Merger.EndpointExpenses
import Mathlib.Tactic

/-! Amortized splitter work for every actual cell of a phase-I dispatch.
This includes reopening a lost selected endpoint, the exact endpoint pops,
and restoring open slices or persistent brackets for the next operation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "Old" => SiteEnd S V K
local notation "Ev" => PhaseEvent S T H

def StoredOpening.work {p q : PointCertificate S V K} {s : PayloadState S} {a : Former p T U H} {b : Former q T U H} (o : StoredOpening a b s) : ℕ :=
  (s.rows.query s.state o.history (fun v => v.test a.red b.blue) o.bits).2

theorem StoredOpening.charge {p q : PointCertificate S V K} {s : PayloadState S} {a : Former p T U H} {b : Former q T U H} (o : StoredOpening a b s) :
    o.work+sliceCredit (s.rows.left (o.i+1) o.bound)+sliceCredit (s.rows.right (o.i+1) o.bound) ≤ s.credit+18 := by
  have cost := search_credit s.rows s.state o.history (fun v => v.test a.red b.blue) o.bits
  dsimp only at cost
  rw [o.observed] at cost
  exact cost

def Expenses.reopen (a b : Expenses) (w : ℕ) : Expenses :=
  let c := a.join b
  {c with rounds:=c.rounds+w, events:=c.events+1}

inductive ResumeExpenses (w : EdgeWindows S U) {p q : PointCertificate S V K} (s : PayloadState S) :
    {a : Former p T U H} → {b : Former q T U H} → {F : List (SiteBand S T H)} → ResumeRun w s a b F → Expenses → Prop
  | retained (c d : PointCertificate S T H) (ep eq) (run : PayloadRun w (.selected c) (.selected d) s bands n)
      (events : List Ev) (log : RecordedEvents w (.selected c) (.selected d) s events) (ordered : EventList w (.selected c) (.selected d) events) (output : log.Production bands n) :
      ResumeExpenses w s (.retained c d ep eq run) ⟨n,(bands.map StoredBand.openCredit).sum,events.length,0,0,(events.map (PhaseEvent.work w)).sum⟩
  | reopened {a : Former p T U H} {b : Former q T U H} (inv) (o : StoredOpening a b s) (t : InitialEnd S T U H) (cl)
      (l : PayloadInitial w a.endpoint t (s.rows.left (o.i+1) o.bound) F) (r : PayloadInitial w t b.endpoint (s.rows.right (o.i+1) o.bound) G)
      (left : OpenExpenses w l m) (right : OpenExpenses w r n) : ResumeExpenses w s (.reopened inv o t cl l r) (m.reopen n o.work)

theorem ResumeRun.expenses {W : EdgeWindows S U} {p q : PointCertificate S V K} {s : PayloadState S} {a b F}
    (run : ResumeRun (T:=T) (H:=H) W s (p:=p) (q:=q) a b F) (rows : SliceRows p.origin q.origin s.rows)
    (model : RoofSite S T U H p.origin.1 q.origin.1) :
    ∃ z : Expenses, ResumeExpenses W s run z ∧ z.rounds+z.saved≤s.credit+21*z.events+z.scans+1 ∧ z.scans≤4 := by
  cases run with
  | retained c d ep eq r =>
    have localModel : RoofSite S T U H c.origin.1 d.origin.1 := by rwa [←ep,←eq]
    obtain ⟨es,log,ord,_,cost,size⟩ := r.recordedAccountWired localModel
    have start : OpenStart s (.selected c) (.selected d) := by simp [OpenStart,SiteEnd.redExit,SiteEnd.blueExit]
    refine ⟨_,.retained c d ep eq r es log ord size,?_,by change 0 ≤ 4; decide⟩
    simpa only [Nat.add_zero,r.open_credits start] using cost
  | @reopened F G a b inv o t cl left right =>
    have same : t.point=(s.rows.get o.i o.bound).p := by cases cl with | inside _ eq => exact eq | inverted => rfl
    have mem : s.rows.get o.i o.bound ∈ s.rows.items := by rw [←s.rows.atIndex]; apply List.getElem_mem
    obtain ⟨lo,hi⟩ := rows.contained _ mem
    obtain ⟨l,lex,lh,ls⟩ := left.expenses (by rw [a.point_eq,same]; exact model.restrict le_rfl hi)
    obtain ⟨r,rex,rh,rs⟩ := right.expenses (by rw [b.point_eq,same]; exact model.restrict lo le_rfl)
    have charge := o.charge
    have clips (i : InitialEnd S T U H) : i.inversions≤1 := by cases i <;> simp [InitialEnd.inversions]
    refine ⟨_,.reopened inv o t cl left right lex rex,?_,?_⟩
    · dsimp only [Expenses.join,Expenses.reopen]; omega
    · have := clips a.endpoint; have := clips b.endpoint; have := clips t
      dsimp only [Expenses.reopen,Expenses.join]; omega

inductive CellExpenses (w : EdgeWindows S U) : {p q : Old} → {c : StoredCell p q} →
    {a : Updated T U H p} → {b : Updated T U H q} → {F : List (SiteBand S T H)} → StoredCellRun w c a b F → Expenses → Prop
  | suspended (p q : PointCertificate S V K) (s : PayloadState S) (rows gap colors a b) (r : ResumeRun w s (p:=p) (q:=q) a b bands)
      (paid : ResumeExpenses w s r z) : CellExpenses w (.suspended p q s rows gap colors a b r) z
  | opened (p q : Old) (s : Slice (SiteInput S)) (rows edge ord) (a : Updated T U H p) (b : Updated T U H q)
      (r : PayloadInitial w a.current b.current s bands) (paid : OpenExpenses w r z) : CellExpenses w (.opened p q s rows edge ord a b r) z

theorem StoredCellRun.expenses {W : EdgeWindows S U} {p q : Old} {c : StoredCell p q} {a b F}
    (run : StoredCellRun (T:=T) (H:=H) W c a b F) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ z : Expenses, CellExpenses W run z ∧ z.rounds+z.saved≤c.energy+21*z.events+5 := by
  cases run with
  | suspended p q s rows gap colors a b r =>
    obtain ⟨z,ex,bound,scans⟩ := r.expenses rows model
    exact ⟨_,.suspended p q s rows gap colors a b r ex,by simp only [StoredCell.energy]; omega⟩
  | opened p q s rows edge ord a b r =>
    obtain ⟨z,ex,bound,scans⟩ := r.expenses (by rwa [a.point,b.point])
    have clips (i : InitialEnd S T U H) : i.inversions≤1 := by cases i <;> simp [InitialEnd.inversions]
    have := clips a.current; have := clips b.current
    exact ⟨_,.opened p q s rows edge ord a b r ex,by simp only [StoredCell.energy]; omega⟩

inductive DispatchExpenses (w : EdgeWindows S U) : {p q : Old} → {ss : StoredSites p q} →
    {a : Updated T U H p} → {arr : ColumnArray (UpperChain U)} → {F : List (SiteBand S T H)} → StoredDispatch w ss a arr F → Expenses → Prop
  | done (p : Old) (a : Updated T U H p) (arr : ColumnArray (UpperChain U)) :
      DispatchExpenses w (.done p a arr) ⟨0,0,0,0,0,0⟩
  | step {p q r : Old} {cell : StoredCell p q} {tail : StoredSites q r}
      (arr : ColumnArray (UpperChain U)) (a : Updated T U H p) (b : Updated T U H q) (compared)
      (run : StoredCellRun w cell a b F) (rest : StoredDispatch w tail b (arr.align q.point.1).2.1 G)
      (front : CellExpenses w run l) (back : DispatchExpenses w rest h) :
      DispatchExpenses w (.step arr a b compared run rest) (l.join h)

theorem StoredDispatch.expenses {W : EdgeWindows S U} {p q : Old} {ss : StoredSites p q} {a arr F}
    (pass : StoredDispatch (T:=T) (H:=H) W ss a arr F) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ z : Expenses, DispatchExpenses W pass z ∧ z.rounds+z.saved≤ss.energy+21*z.events+5*ss.cuts.length := by
  induction pass with
  | done => exact ⟨_,.done ..,by simp [StoredSites.energy,StoredSites.cuts]⟩
  | @step F G p q r cell tail arr a b comp run _ ih =>
    obtain ⟨c,first,cost⟩ := run.expenses (model.restrict le_rfl tail.order)
    obtain ⟨t,rest,bound⟩ := ih (model.restrict cell.order le_rfl)
    refine ⟨_,.step arr a b comp run _ first rest,?_⟩
    simp only [Expenses.join,StoredSites.energy,StoredSites.cuts,List.length_cons]
    omega

end DCH.Merger
