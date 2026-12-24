module

public import DCH.Merger.Machine.ScanPivotDynamicResumedRows
public import DCH.Merger.Machine.ScanPivotDynamicShifted
public import DCH.Merger.Machine.ScanPivotDynamicAlignedSlots
import Mathlib.Tactic

/-! The read oracle stored by a resumed search and the chain oracle agree at every legal comparison. All control, selected ranks, and elapsed time can therefore reuse the existing special search. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open TreeSplitter
variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {p q : PointCertificate S T G} {sl : Slice (SiteInput S)} {ys : List ℝ}
  {j : SplitterJoin.Closed ys} {i : ℕ}
  {read : ℝ → SiteInput S} {fallback : SiteInput S}

def Agrees (ys : List ℝ) (read : ℝ → SiteInput S) (fallback : SiteInput S) :=
  ∀i (h : i<ys.length), read ys[i]=chainRecord S fallback ys[i]

theorem can_read (job : GapResume j p q tab sl) (input : SiteInput S) :
    Agrees ys job.read input := by
  have keys := resumed_keys job
  intro i hi
  have lt : i<sl.size := by simpa [keys] using hi
  rw [resumed_item job lt hi]
  have key : ys[i]=(sl.get i lt).p.1 := by
    have same := congrArg (fun xs => xs[i]?) keys
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (by simpa using lt : i<sl.items.length),Option.map_some,
      Option.some.injEq,sl.atIndex _ lt] using same
  rw [key]
  let u := sl.get i lt
  exact (SiteInput.unique ((siteKeys_rows input u.p u.p).lookup u.ray.vertex ⟨le_rfl,le_rfl⟩)).symm

def via_keys (a : JoinQuery j p q read) (valid : Agrees ys read fallback) :
    JoinQuery j p q (chainRecord S fallback) :=
  ⟨a.colors,a.sorted,a.shrink,fun i hi => by rw [←valid i hi];exact a.bits i hi⟩

theorem agreed (a : JoinQuery j p q read) (valid : Agrees ys read fallback) :
    (via_keys a valid).answer=a.answer ∧ (via_keys a valid).work=a.work := ⟨rfl,rfl⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
