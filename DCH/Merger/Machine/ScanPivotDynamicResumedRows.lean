module

public import DCH.Merger.ReverseWingRead
import Mathlib.Tactic

/-! A resumed joined search can have an arbitrary certified oracle. Its answers are the records actually stored at the corresponding candidate addresses. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
open TreeSplitter
variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {p q : PointCertificate S T G} {sl : Slice (SiteInput S)} {ys : List ℝ}
  {j : SplitterJoin.Closed ys} {l r : TreeSplitter.Open ℝ} {x : ℝ} {i : ℕ}
  {read : ℝ → SiteInput S} {a : JoinQuery j p q read}

theorem resumed_keys (job : GapResume j p q tab sl) :
    ys=sl.items.map (fun x => x.p.1) := by
  have cols := congrArg (List.map Prod.fst) job.rows.points
  rw [closedPart_keys] at cols
  simpa only [List.map_map,Function.comp_def] using job.keys.trans cols.symm

theorem resumed_item (job : GapResume j p q tab sl) (lt : i<sl.size) (valid : i<ys.length) :
    job.read ys[i]=sl.get i lt := by
  have key : ys[i]=(sl.get i lt).p.1 := by
    have same := congrArg (fun xs => xs[i]?) (resumed_keys job)
    simpa only [List.getElem?_map,List.getElem?_eq_getElem valid,
      List.getElem?_eq_getElem (by simpa using lt : i<sl.items.length),Option.map_some,
      Option.some.injEq,sl.atIndex _ lt] using same
  rw [key]
  exact SiteInput.unique (job.candidates.lookup (sl.get i lt).ray.vertex (job.rows.contained _
    (by rw [←sl.atIndex];exact List.getElem_mem _)))

theorem resumed_rank (said : a.answer=.split l x r)
    (at_ : SplitterJoin.SplitAt i (j.split a.colors a.shrink).val.reply) : l.ends.size=i := by
  have data_ := (j.split a.colors a.shrink).property.1
  change (joinedAnswer a.sorted a.colors (j.split a.colors a.shrink).val.reply data_).val=_
    at said
  generalize (j.split a.colors a.shrink).val.reply=ans at data_ said at_
  cases ans with
  | suspended => contradiction
  | split low p high =>
    simp only [joinedAnswer,TreeSplitter.Answer.split.injEq] at said
    obtain ⟨front,tail,_,rank,seq,_⟩ := at_
    rw [←said.1]
    change low.size=i
    rw [low.size_ok,seq,List.length_append,rank]
    rfl

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
