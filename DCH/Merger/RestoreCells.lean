module

public import DCH.Merger.SeedCells
import Mathlib.Tactic

/-! Every stable site emitted by the first phase still uses the same
unchanged backing at the correct absolute indices. This includes both
children of a reopened old splitter and all trimmed endpoint inversions. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "Old" => SiteEnd S V K

structure Archived (t : CandidateTable S) (p q : End) where
  saved : PayloadState S
  valid : (StoredBand.normal p q saved).Valid
  frame : CandidateFrame t p.point q.point saved.rows

def Archived.cell {t : CandidateTable S} {p q : End} (a : Archived t p q) : StoredCell p q := .fromNormal a.valid

theorem Archived.cell_framed {t : CandidateTable S} {p q : End} (a : Archived t p q) : a.cell.Framed t := by
  cases p <;> cases q <;> exact a.frame

def Available (t : CandidateTable S) (bs : List (SiteBand S T H)) :=
  ∀ p q, SiteBand.ordinary (.normal p q) ∈ bs → Nonempty (Archived t p q)

theorem Available.append {t : CandidateTable S} {F G : List (SiteBand S T H)} (a : Available t F) (b : Available t G) :
    Available t (F++G) := fun p q h => (List.mem_append.mp h).elim (a p q) (b p q)


theorem PayloadRun.archives {W : EdgeWindows S U} {p q : End} {s bs n} (run : PayloadRun W p q s bs n)
    (t : CandidateTable S) (frame : CandidateFrame t p.point q.point s.rows) :
    ∀ a b st, StoredBand.normal a b st∈bs → (StoredBand.normal a b st).Valid ∧ CandidateFrame t a.point b.point st.rows := by
  induction run with
  | zero => simp
  | suspend f pause ord rows =>
    intro a b st mem
    obtain ⟨rfl,rfl,rfl⟩ := StoredBand.normal.inj (List.mem_singleton.mp mem)
    exact ⟨⟨rows,ord,f.bits,pause.covered⟩,frame⟩
  | select f a c origin l r _ _ il ir =>
    obtain ⟨lf,rf⟩ := frame.ssplit a.rank a.bound
    intro u v st mem
    rcases List.mem_append.mp mem with h|h
    · exact il (by simpa only [SiteEnd.point,origin,PayloadPivot.row,PayloadPivot.left,PayloadPivot.right,PayloadState.fresh] using lf) u v st h
    · exact ir (by simpa only [SiteEnd.point,origin,PayloadPivot.row,PayloadPivot.left,PayloadPivot.right,PayloadState.fresh] using rf) u v st h
  | invert f a e g hit _ _ il ir =>
    obtain ⟨lf,rf⟩ := frame.ssplit a.rank a.bound
    intro u v st mem
    rcases List.mem_append.mp mem with h|h
    · exact il (lf.trimHigh e.point hit.left.2.le) u v st h
    · rcases List.mem_cons.mp h with h|h
      · cases h
      · exact ir (rf.trimLow g.point hit.right.1.le) u v st h

theorem PayloadRun.available {W : EdgeWindows S U} {p q : End} {s bs n} (run : PayloadRun W p q s bs n)
    (t : CandidateTable S) (frame : CandidateFrame t p.point q.point s.rows) : Available t ((bs.map StoredBand.band).map .ordinary) := by
  intro a b mem
  obtain ⟨z,hm,eq⟩ := List.mem_map.mp mem
  cases eq
  obtain ⟨g,hg,eq⟩ := List.mem_map.mp hm
  cases g with
  | inverted => cases eq
  | normal p q st =>
    obtain ⟨rfl,rfl⟩ := Band.normal.inj eq
    obtain ⟨v,fr⟩ := run.archives t frame _ _ st hg
    exact ⟨⟨st,v,fr⟩⟩

theorem PayloadInitial.available {W : EdgeWindows S U} {p q : InitialEnd S T U H} {s bs} (run : PayloadInitial W p q s bs)
    (t : CandidateTable S) (frame : CandidateFrame t p.point q.point s) : Available t bs := by
  induction run with
  | collapsed => intro _ _ h; cases h
  | repair run => exact run.available t frame
  | allLeft => intro _ _ h; simp at h
  | allRight => intro _ _ h; simp at h
  | «prefix» _ _ e _ range _ _ ih =>
    intro a b h
    exact ih (frame.trimLow e.point range.1.le) a b (by simpa using h)
  | «suffix» _ _ e _ range _ _ ih =>
    intro a b h
    exact ih (frame.trimHigh e.point range.2.le) a b (by simpa using h)

theorem ResumeRun.available {W : EdgeWindows S U} {p q : PointCertificate S V K} {s : PayloadState S} {a b bs}
    (run : ResumeRun (T:=T) (H:=H) W s (p:=p) (q:=q) a b bs) (t : CandidateTable S) (frame : CandidateFrame t p.origin q.origin s.rows) :
    Available t bs := by
  cases run with
  | retained c d ep eq run => exact run.available t (by simpa only [SiteEnd.point,←ep,←eq] using frame)
  | @reopened F G a b inv o j cl left right =>
    have me : j.point=(s.rows.get o.i o.bound).p := by cases cl with | inside c eq => exact eq | inverted => rfl
    obtain ⟨l,r⟩ := frame.ssplit o.i o.bound
    exact (left.available t (by simpa only [a.point_eq,me] using l)).append
      (right.available t (by simpa only [b.point_eq,me] using r))

theorem StoredCellRun.available {W : EdgeWindows S U} {p q : Old} {c : StoredCell p q} {a b bs}
    (run : StoredCellRun (T:=T) (H:=H) W c a b bs) (t : CandidateTable S) (frame : c.Framed t) : Available t bs := by
  cases run with
  | suspended _ _ _ _ _ _ _ _ run => exact run.available t frame
  | opened p q s rows edge ord a b run => exact run.available t (by simpa only [a.point,b.point,StoredCell.Framed] using frame)

theorem StoredDispatch.available {W : EdgeWindows S U} {p q : Old} {ss : StoredSites p q} {a arr bs}
    (run : StoredDispatch (T:=T) (H:=H) W ss a arr bs) (t : CandidateTable S) (frame : ss.Framed t) : Available t bs := by
  induction run with
  | done => intro _ _ h; cases h
  | step arr a b compared first _ ih => exact (first.available t frame.1).append (ih frame.2)

end DCH.Merger
