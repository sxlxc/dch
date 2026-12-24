module

public import DCH.Merger.OpenCredit
import Mathlib.Tactic

/-! Record the exact splitter rounds, endpoint trim operations, retained
credits and edge-pair visits of every initially open construction site. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "IE" => InitialEnd S T U H
local notation "Ev" => PhaseEvent S T H

structure Expenses where
  rounds : ℕ
  saved : ℕ
  events : ℕ
  scans : ℕ
  visits : ℕ
  rayWork : ℕ

def Expenses.join (a b : Expenses) : Expenses :=
  ⟨a.rounds+b.rounds,a.saved+b.saved,a.events+b.events,a.scans+b.scans,a.visits+b.visits,a.rayWork+b.rayWork⟩

def Expenses.edge (a : Expenses) (trim visits : ℕ) : Expenses :=
  ⟨a.rounds+trim,a.saved,a.events,a.scans+1,a.visits+visits,a.rayWork⟩

def leftVisits (w : EdgeWindows S U) (a b : ℝ) := (scanInversion a b (w a b).1.middle (w a b).2.middle).visits

def rightVisits (w : EdgeWindows S U) (a b : ℝ) := (scanBackward a b (w a b).1.middle.reverse (w a b).2.middle.reverse).visits

inductive OpenExpenses (w : EdgeWindows S U) :
    {p q : IE} → {s : Slice (SiteInput S)} → {bs : List (SiteBand S T H)} → PayloadInitial w p q s bs → Expenses → Prop
  | collapsed {p q : IE} {s : Slice (SiteInput S)} (eq : p.point.1=q.point.1) :
      OpenExpenses w (.collapsed (s:=s) eq) ⟨0,0,0,0,0,0⟩
  | refined {p q : End} {s : Slice (SiteInput S)} (run : PayloadRun w p q (.fresh s) bs n)
      (events : List Ev) (log : RecordedEvents w p q (.fresh s) events) (ordered : EventList w p q events) (output : log.Production bs n) :
      OpenExpenses w (.repair run) ⟨n,(bs.map StoredBand.openCredit).sum,events.length,0,0,(events.map (PhaseEvent.work w)).sum⟩
  | allLeft {a : Point} {q : IE} {s : Slice (SiteInput S)} (inner inv width no strict) :
      OpenExpenses w (.allLeft (s:=s) (a:=a) (q:=q) inner inv width no strict) ⟨0,0,0,1,leftVisits w a.1 q.point.1,0⟩
  | allRight {b : Point} {p : IE} {s : Slice (SiteInput S)} (inner inv width no strict) :
      OpenExpenses w (.allRight (s:=s) (b:=b) (p:=p) inner inv width no strict) ⟨0,0,0,1,rightVisits w p.point.1 b.1,0⟩
  | prefixStep {a : Point} {q : IE} {s : Slice (SiteInput S)} (inner inv) (e : EdgeEquality S T H) (found range strict)
      (rest : PayloadInitial w (.fixed (.equality e)) q (trimSlice .low e.point.1 s).1 bs) (paid : OpenExpenses w rest b) :
      OpenExpenses w (.prefix (a:=a) inner inv e found range strict rest) (b.edge (trimSlice .low e.point.1 s).2 (leftVisits w a.1 q.point.1))
  | suffixStep {b : Point} {p : IE} {s : Slice (SiteInput S)} (inner inv) (e : EdgeEquality S T H) (found range strict)
      (rest : PayloadInitial w p (.fixed (.equality e)) (trimSlice .high e.point.1 s).1 bs) (paid : OpenExpenses w rest a) :
      OpenExpenses w (.suffix (b:=b) inner inv e found range strict rest) (a.edge (trimSlice .high e.point.1 s).2 (rightVisits w p.point.1 b.1))

theorem PayloadInitial.expenses {W : EdgeWindows S U} {p q : IE} {s bs} (run : PayloadInitial W p q s bs)
    (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ b : Expenses, OpenExpenses W run b ∧ b.rounds+b.saved ≤ sliceCredit s+21*b.events+b.scans+1 ∧
      b.scans≤p.inversions+q.inversions := by
  induction run with
  | collapsed eq => exact ⟨_,.collapsed eq,by simp,by simp⟩
  | repair run =>
    obtain ⟨es,log,ord,_,cost,size⟩ := run.recordedAccountWired model
    refine ⟨_,.refined run es log ord size,?_,by simp⟩
    simpa only [run.open_credits (fun _ => rfl),PayloadState.fresh_credit,Nat.add_zero] using cost
  | allLeft inner inv width no strict => exact ⟨_,.allLeft inner inv width no strict,by simp,by simp [InitialEnd.inversions]⟩
  | allRight inner inv width no strict => exact ⟨_,.allRight inner inv width no strict,by simp,by simp [InitialEnd.inversions]⟩
  | @«prefix» s F a q inner inv e found range strict rest ih =>
    obtain ⟨b,paid,cost,count⟩ := ih (model.restrict range.1.le le_rfl)
    have trim := trim_credit .low e.point.1 s
    refine ⟨_,.prefixStep inner inv e found range strict rest paid,?_,?_⟩
    · dsimp only [Expenses.edge]; omega
    · dsimp only [Expenses.edge,InitialEnd.inversions] at count ⊢; omega
  | @«suffix» s F b p inner inv e found range strict rest ih =>
    obtain ⟨a,paid,cost,count⟩ := ih (model.restrict le_rfl range.2.le)
    have trim := trim_credit .high e.point.1 s
    refine ⟨_,.suffixStep inner inv e found range strict rest paid,?_,?_⟩
    · dsimp only [Expenses.edge]; omega
    · dsimp only [Expenses.edge,InitialEnd.inversions] at count ⊢; omega

end DCH.Merger
