module

public import DCH.Merger.Machine.ScanPivotJoinVisit
public import DCH.Merger.Machine.ScanPivotJoinHistory
import Mathlib.Tactic

/-! For any actual three-block record on the exchanged list, select its new active record and execute the query represented at the root of its splitter log on the original source heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open TreeSplitter
variable {S T U : Finset Point} {G : Finset Shortcut} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {tab : CandidateTable S} {rs qs : List (Exchange.Record tab T G)}
  {r : Exchange.Record tab T G} {n m : ℕ}

theorem picked (post_ : Posting heap loc xs tab rs qs n) (used : r∈rs) :
    r.active∈qs ∧ ∃k,Attached heap loc xs r.handle k ∧ k≤n := by
  induction post_ with
  | nil => cases used
  | cons seen _ ih =>
    rcases List.mem_cons.mp used with eq|later
    · subst r
      exact ⟨List.mem_cons_self,_,seen,by omega⟩
    · obtain ⟨mem,_,frame,cost⟩ := ih later
      exact ⟨List.mem_cons_of_mem _ mem,_,frame,by omega⟩

variable {p q : PointCertificate S T G} {read : ℝ → SiteInput S} {s : GapState read p q}
  {sep : p.right.1<q.left.1} {full : Slice (SiteInput S)} {rows : SliceRows p.origin q.origin full}
  {frame : CandidateFrame tab p.origin q.origin full} {keys : s.keys=full.items.map (fun u => u.p.1)}
  {j : SplitterJoin.Closed s.keys}
local notation "gap_" => HeldCell.joined p q read s sep full rows frame keys
local notation "record_" => Exchange.Record.mk (SiteEnd.selected p) (SiteEnd.selected q) gap_
local notation "st_" => Archived.saved (HeldCell.active gap_)

theorem retrieve (seen : Attached heap loc xs (gap_) m) (mode : s.splitter=.joined j) :
    Window heap loc full (segmentOf xs full) ∧
      Prepared (st_) j.blocks.left.size j.stop true ∧ m=64*(j.stop-j.blocks.left.size) := by
  cases seen with
  | fresh _ other => exact (other _ mode).elim
  | gap t eq frame ready =>
    obtain rfl : t=j := Closed.joined.inj (eq.symm.trans mode)
    exact ⟨frame,ready,rfl⟩

variable {w : EdgeWindows S U} {es : List (PhaseEvent S T G)} {bands : List (StoredBand S T G)}

theorem joined_visit {log : RecordedEvents w (.selected p) (.selected q) (st_) es}
    (post_ : Posting heap loc xs tab rs qs n) (used : (record_)∈rs)
    (mode : s.splitter=.joined j) (events : log.Output bands m) :
    (record_).active∈qs ∧
      64*(j.stop-j.blocks.left.size)≤n ∧
      ∃k u,Visit heap loc (segmentOf xs full)
        (mount (segmentOf xs full) j.blocks.left.size j.stop true (numericToken (st_)))
        j.blocks.left.size j.stop log bands m k u ∧
        32*k+32*u≤2048*(j.stop-j.blocks.left.size)+6000*m := by
  obtain ⟨member,t,seen,upper⟩ := picked post_ used
  obtain ⟨win,h,rfl⟩ := retrieve seen mode
  obtain ⟨k,u,run,fee⟩ := visit (log:=log) events win h
  refine ⟨member,upper,k,u,run,?_⟩
  simp only [available,↓reduceIte] at fee
  omega

end DCH.Merger.Physical.PaperReplace.Direct.Junction
