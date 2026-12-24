module

public import DCH.Merger.DispatchEvents
public import DCH.Merger.OutputOrigins
import Mathlib.Tactic

/-! Propagate proof of the selected pivots' presence through endpoint
scans, reopened splitters, and each first-phase historical record. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "IE" => InitialEnd S T U H
local notation "Old" => SiteEnd S V K
local notation "Ev" => PhaseEvent S T H

theorem OpenExpenses.log_chosen {W : EdgeWindows S U} {p q : IE} {s F z} {run : PayloadInitial W p q s F} (ex : OpenExpenses W run z) :
    ∃ es : List Ev, DispatchLog W p.point.1 q.point.1 es ∧ es.length=z.events ∧ (es.map (PhaseEvent.work W)).sum=z.rayWork ∧
      PhaseEvent.selections es⊆siteOrigins F := by
  induction ex with
  | collapsed | allLeft | allRight => exact ⟨[],.empty ..,rfl,rfl,by simp [PhaseEvent.selections]⟩
  | refined r es rec ord size => exact ⟨es,ord.dispatchLog,rfl,rfl,by rw [packed_origins]; exact size.kept⟩
  | prefixStep _ _ _ _ range _ _ _ ih =>
    obtain ⟨es,h,count,work,keep⟩ := ih
    exact ⟨es,h.weaken range.1.le le_rfl,count,work,by rwa [reversed_prepend]⟩
  | suffixStep _ _ _ _ range _ _ _ ih =>
    obtain ⟨es,h,count,work,keep⟩ := ih
    exact ⟨es,h.weaken le_rfl range.2.le,count,work,by rwa [reversed_append]⟩

theorem ResumeExpenses.log_chosen {W : EdgeWindows S U} {p q : PointCertificate S V K} {s : PayloadState S}
    {a : Former p T U H} {b : Former q T U H} {F z} {run : ResumeRun W s a b F} (ex : ResumeExpenses W s run z)
    (rows : SliceRows p.origin q.origin s.rows) :
    ∃ es : List Ev, DispatchLog W p.origin.1 q.origin.1 es ∧ es.length≤z.events ∧ z.events≤es.length+1 ∧
      (es.map (PhaseEvent.work W)).sum=z.rayWork ∧ PhaseEvent.selections es⊆siteOrigins F := by
  cases ex with
  | retained c d ep eq r es log ord size =>
    exact ⟨es,by simpa only [ep,eq,SiteEnd.point] using ord.dispatchLog,Nat.le_refl _,Nat.le_succ _,rfl,
      by rw [packed_origins]; exact size.kept⟩
  | @reopened F G m n a b inv o t cl l r left right =>
    have same : t.point=(s.rows.get o.i o.bound).p := by cases cl with | inside _ eq => exact eq | inverted => rfl
    have mem : s.rows.get o.i o.bound ∈ s.rows.items := by rw [←s.rows.atIndex]; apply List.getElem_mem
    obtain ⟨lo,hi⟩ := rows.contained _ mem
    obtain ⟨le,lh,lc,lw,lk⟩ := left.log_chosen
    obtain ⟨re,rh,rc,rw,rk⟩ := right.log_chosen
    rw [a.point_eq,same] at lh
    rw [b.point_eq,same] at rh
    refine ⟨le++re,lh.join rh lo hi,?_,?_,?_,?_⟩
    · simp [Expenses.reopen,Expenses.join,lc,rc]
    · simp [Expenses.reopen,Expenses.join,lc,rc]
    · simp [Expenses.reopen,Expenses.join,lw,rw]
    · rw [selected_events_append,siteOrigins_append]; exact Finset.union_subset_union lk rk

theorem CellExpenses.log_chosen {W : EdgeWindows S U} {p q : Old} {c : StoredCell p q} {a : Updated T U H p} {b : Updated T U H q} {F z}
    {run : StoredCellRun W c a b F} (ex : CellExpenses W run z) :
    ∃ es : List Ev, DispatchLog W p.point.1 q.point.1 es ∧ es.length≤z.events ∧ z.events≤es.length+1 ∧
      (es.map (PhaseEvent.work W)).sum=z.rayWork ∧ PhaseEvent.selections es⊆siteOrigins F := by
  cases ex with
  | suspended p q s rows gap colors a b r paid => exact paid.log_chosen rows
  | opened p q s rows edge ord a b r paid =>
    obtain ⟨es,h,c,work,keep⟩ := paid.log_chosen
    rw [a.point,b.point] at h
    exact ⟨es,h,c.le,by omega,work,keep⟩

end DCH.Merger
