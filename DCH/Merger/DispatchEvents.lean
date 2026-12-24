module

public import DCH.Merger.DispatchScanBound
import Mathlib.Tactic

/-! The ordinary refinements in a whole saved-site dispatch have a single
ordered log of selected and inverted pivots. Only the initial reopening
pivot of a formerly suspended site is counted separately. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "Old" => SiteEnd S V K
local notation "IE" => InitialEnd S T U H
local notation "Ev" => PhaseEvent S T H

structure DispatchLog (W : EdgeWindows S U) (l r : ℝ) (es : List Ev) : Prop where
  realized : ∀ e∈es, e.Realized W
  inside : ∀ e∈es, e.pivot.p.1∈Ioo l r
  extent : ∀ e∈es, l≤e.low ∧ e.high≤r
  pivots : es.Pairwise fun e f => e.pivot.p.1<f.pivot.p.1
  apart : es.Pairwise fun e f => e.high≤f.low

theorem DispatchLog.empty (W : EdgeWindows S U) (l r : ℝ) : DispatchLog (H:=H) (T:=T) W l r [] := by constructor <;> simp

theorem DispatchLog.weaken {W : EdgeWindows S U} {l a b r : ℝ} {es : List Ev} (h : DispatchLog W a b es)
    (lo : l≤a) (hi : b≤r) : DispatchLog W l r es :=
  ⟨h.realized,fun e he => ⟨lo.trans_lt (h.inside e he).1,(h.inside e he).2.trans_le hi⟩,
    fun e he => ⟨lo.trans (h.extent e he).1,(h.extent e he).2.trans hi⟩,h.pivots,h.apart⟩

theorem DispatchLog.join {W : EdgeWindows S U} {l m r : ℝ} {xs ys : List Ev}
    (a : DispatchLog W l m xs) (b : DispatchLog W m r ys) (left : l≤m) (right : m≤r) : DispatchLog W l r (xs++ys) := by
  have al := a.weaken le_rfl right
  have br := b.weaken left le_rfl
  refine ⟨fun e he => (List.mem_append.mp he).elim (al.realized e) (br.realized e),
    fun e he => (List.mem_append.mp he).elim (al.inside e) (br.inside e),
    fun e he => (List.mem_append.mp he).elim (al.extent e) (br.extent e),
    List.pairwise_append.mpr ⟨a.pivots,b.pivots,?_⟩,List.pairwise_append.mpr ⟨a.apart,b.apart,?_⟩⟩
  · exact fun e he f hf => (a.inside e he).2.trans (b.inside f hf).1
  · exact fun e he f hf => (a.extent e he).2.trans (b.extent f hf).1

theorem EventList.dispatchLog {W : EdgeWindows S U} {p q : SiteEnd S T H} {es : List Ev} (log : EventList W p q es) :
    DispatchLog W p.point.1 q.point.1 es := by
  have lo : p.point.1≤p.toRight.1 := by cases p with | equality => rfl | selected c => exact c.origin_mem.2
  have hi : q.toLeft.1≤q.point.1 := by cases q with | equality => rfl | selected c => exact c.origin_mem.1
  exact ⟨log.realized,log.interior,fun e h => ⟨lo.trans (log.fits e h).1,(log.fits e h).2.trans hi⟩,log.pivots,log.ordered⟩

theorem OpenExpenses.log {W : EdgeWindows S U} {p q : IE} {s F z} {run : PayloadInitial W p q s F} (ex : OpenExpenses W run z) :
    ∃ es : List Ev, DispatchLog W p.point.1 q.point.1 es ∧ es.length=z.events ∧ (es.map (PhaseEvent.work W)).sum=z.rayWork := by
  induction ex with
  | collapsed | allLeft | allRight => exact ⟨[],.empty ..,rfl,rfl⟩
  | refined _ es _ ord => exact ⟨es,ord.dispatchLog,rfl,rfl⟩
  | prefixStep _ _ _ _ range _ _ _ ih =>
    obtain ⟨es,h,count,work⟩ := ih
    exact ⟨es,h.weaken range.1.le le_rfl,count,work⟩
  | suffixStep _ _ _ _ range _ _ _ ih =>
    obtain ⟨es,h,count,work⟩ := ih
    exact ⟨es,h.weaken le_rfl range.2.le,count,work⟩

theorem ResumeExpenses.log {W : EdgeWindows S U} {p q : PointCertificate S V K} {s : PayloadState S}
    {a : Former p T U H} {b : Former q T U H} {F z} {run : ResumeRun W s a b F} (ex : ResumeExpenses W s run z)
    (rows : SliceRows p.origin q.origin s.rows) :
    ∃ es : List Ev, DispatchLog W p.origin.1 q.origin.1 es ∧ es.length≤z.events ∧ z.events≤es.length+1 ∧ (es.map (PhaseEvent.work W)).sum=z.rayWork := by
  cases ex with
  | retained c d ep eq r es log ord =>
    exact ⟨es,by simpa only [ep,eq,SiteEnd.point] using ord.dispatchLog,Nat.le_refl _,Nat.le_succ _,rfl⟩
  | @reopened F G m n a b inv o t cl l r left right =>
    have same : t.point=(s.rows.get o.i o.bound).p := by cases cl with | inside _ eq => exact eq | inverted => rfl
    have mem : s.rows.get o.i o.bound ∈ s.rows.items := by rw [←s.rows.atIndex]; apply List.getElem_mem
    obtain ⟨lo,hi⟩ := rows.contained _ mem
    obtain ⟨le,lh,lc,lw⟩ := left.log
    obtain ⟨re,rh,rc,rw⟩ := right.log
    rw [a.point_eq,same] at lh
    rw [b.point_eq,same] at rh
    refine ⟨le++re,lh.join rh lo hi,?_,?_,?_⟩ <;> simp [Expenses.reopen,Expenses.join,lc,rc,lw,rw]

theorem CellExpenses.log {W : EdgeWindows S U} {p q : Old} {c : StoredCell p q} {a : Updated T U H p} {b : Updated T U H q} {F z}
    {run : StoredCellRun W c a b F} (ex : CellExpenses W run z) :
    ∃ es : List Ev, DispatchLog W p.point.1 q.point.1 es ∧ es.length≤z.events ∧ z.events≤es.length+1 ∧ (es.map (PhaseEvent.work W)).sum=z.rayWork := by
  cases ex with
  | suspended p q s rows gap colors a b r paid => exact paid.log rows
  | opened p q s rows edge ord a b r paid =>
    obtain ⟨es,h,c,work⟩ := paid.log
    rw [a.point,b.point] at h
    exact ⟨es,h,c.le,by omega,work⟩

theorem DispatchExpenses.log {W : EdgeWindows S U} {p q : Old} {ss : StoredSites p q} {a : Updated T U H p} {arr F z}
    {pass : StoredDispatch W ss a arr F} (ex : DispatchExpenses W pass z) :
    ∃ es : List Ev, DispatchLog W p.point.1 q.point.1 es ∧ es.length≤z.events ∧ z.events≤es.length+ss.cuts.length ∧ (es.map (PhaseEvent.work W)).sum=z.rayWork := by
  induction ex with
  | done => exact ⟨[],.empty ..,by rfl,by rfl,rfl⟩
  | @step F G l h p q r cell tail arr a b comp run rest front back ih =>
    obtain ⟨fs,log,low,hi,w⟩ := front.log
    obtain ⟨gs,last,low',hi',w'⟩ := ih
    refine ⟨fs++gs,log.join last cell.order tail.order,?_,?_,?_⟩ <;> simp only [List.length_append,Expenses.join,StoredSites.cuts,List.length_cons,List.map_append,List.sum_append,w,w'] <;> omega

end DCH.Merger
