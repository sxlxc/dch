module

public import DCH.Merger.SearchSpineCrop
public import DCH.Merger.Machine.StationPinBand
import Mathlib.Tactic

/-! Include both endpoints of every reverse repair interval. At a
shared endpoint it is harmless to write the same pin twice, including
the case of a job with no open interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open EqualityIndex Cslib.Algorithms.Lean
open Set ApplyShortcuts ShortcutRuns
open scoped Classical


namespace ClipAccess
variable {heap : Storage} {root : ℕ} {xs pre post mid : List Cell} {u w : Cell}
  {p : Point} {get : Point → EdgeNames} {T : Finset Point} {H : Finset Shortcut}
  {old : List CutGuard} {g : CutGuard}

open CreateShortcuts
variable {labels : List EdgeNames} {ps ys : List Point} {K : Finset Shortcut}

open MarkerGap
open ShortcutGuardScan (Ordered CutHits)
variable {links : CutGuard → ShortcutRuns.Links} {fetch : CutGuard → Point → EdgeNames}

variable {S : Finset Point} {E : Finset Point} {Z : Set ℝ} {a b x : ℝ} {gs : List (MarkerGap S T H)}
  {l cs r fresh : List CutGuard} {o : CreateShortcuts.Result} {edge current : Fields}
  {job : Job} {patch : CutPatch} {N : Finset Shortcut}
open Tape

variable {js : List Job} {strips : List Strip} {ps' : List CutPatch}

variable {after : Point → EdgeNames}

open Stations ReversePatch.Spine
variable {jobs : List Job} {j k : Job} {strip : Strip}

theorem ordered_cases (order : OrderedJobs js) (one : j∈js) (two : k∈js) :
    j=k ∨ j.hi≤k.lo ∨ k.hi≤j.lo := by
  induction js with
  | nil => cases one
  | cons s js ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp one with h|o <;> rcases List.mem_cons.mp two with k'|t
    · exact .inl (h.trans k'.symm)
    · subst j; exact .inr (.inl (before _ t))
    · subst k; exact .inr (.inr (before _ o))
    · exact ih rest o t

theorem end_off (order : OrderedJobs js) (m : j∈js) (pos : x∈Icc j.lo j.hi)
    (edge : x∉Ioo j.lo j.hi) : OffJobs js x := by
  intro k n h
  rcases ordered_cases order m n with rfl|low|high
  · exact edge h
  · exact h.1.not_ge (pos.2.trans low)
  · exact h.2.not_ge (high.trans pos.1)

def oneBand (j : Job) (strip : Strip) :=
  collectRows j.buf strip.rows j.lo j.lo j.hi j.hi

theorem oneBand_ok (valid : j.Valid S T H E Z)
    (done : Written xs T N j.lo j.hi strip)
    (agree : ∀p : Point,p.1∈Icc j.lo j.hi → p.1∉Ioo j.lo j.hi →
      (p∈ClippedChain T H ↔ p∈ClippedChain T N)) :
    Ascending (oneBand j strip).ret ∧ ∀p,p∈(oneBand j strip).ret ↔
      p∈ClippedChain T N ∧ p.1∈Icc j.lo j.hi := by
  obtain ⟨x,cur,pos,buffer⟩ := valid.scan
  have width := pos.1.trans pos.2
  obtain ⟨sort,mem⟩ := closed_buffer cur pos
  have left : Ascending (fromBuffer (cur.collect j.lo j.hi)) := List.Pairwise.imp (fun lt => le_of_lt lt) sort
  have order : Ascending strip.rows := by
    rw [done.exactRows]
    exact List.Pairwise.imp (fun lt => le_of_lt lt) ((upperChain_increasing _).filter _)
  have center (p : Point) : p∈strip.rows ↔ p∈ClippedChain T N ∧ p.1∈Ioo j.lo j.hi := by
    rw [done.exactRows]; exact inner_iff
  simp only [oneBand,buffer,collectRows,TimeM.ret_bind,TimeM.ret_pure,bandRows]
  constructor
  · refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr
      ⟨List.Pairwise.filter _ left,order,?_⟩,List.Pairwise.filter _ left,?_⟩
    · intro p mp q mq
      exact (of_decide_eq_true (List.mem_filter.mp mp).2).2.trans ((center q).mp mq).2.1.le
    · intro p mp q mq
      have ge := (of_decide_eq_true (List.mem_filter.mp mq).2).1
      rcases List.mem_append.mp mp with lp|cp
      · exact (of_decide_eq_true (List.mem_filter.mp lp).2).2.trans (width.trans ge)
      · exact ((center p).mp cp).2.2.le.trans ge
  intro p
  simp only [List.mem_append,List.mem_filter,decide_eq_true_eq,center]
  constructor
  · rintro ((⟨m,h⟩|⟨hit,h⟩)|⟨m,h⟩)
    · have col : p.1∈Icc j.lo j.hi := ⟨h.1,h.2.trans width⟩
      exact ⟨(agree p col (fun u => h.2.not_gt u.1)).mp ((mem _ col).mp m),col⟩
    · exact ⟨hit,h.1.le,h.2.le⟩
    · have col : p.1∈Icc j.lo j.hi := ⟨width.trans h.1,h.2⟩
      exact ⟨(agree p col (fun u => h.1.not_gt u.2)).mp ((mem _ col).mp m),col⟩
  rintro ⟨v,col⟩
  rcases le_or_gt p.1 j.lo with l|l
  · exact .inl (.inl ⟨(mem _ col).mpr ((agree p col (fun u => l.not_gt u.1)).mpr v),col.1,l⟩)
  rcases lt_or_ge p.1 j.hi with r|r
  · exact .inl (.inr ⟨v,l,r⟩)
  exact .inr ⟨(mem _ col).mpr ((agree p col (fun u => r.not_gt u.2)).mpr v),r,col.2⟩

end ClipAccess
end DCH.Merger.Physical.PaperReplace
