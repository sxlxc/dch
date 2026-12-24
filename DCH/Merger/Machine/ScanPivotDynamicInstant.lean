module

public import DCH.Merger.Machine.ScanPivotDynamicCreate
import Mathlib.Tactic

/-! When the special split succeeds immediately, its tests come directly from the source records. The left block size identifies both the actual selected rank and the address sent to both arms. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter

variable {S T : Finset Point} {G : Finset Shortcut} {heap : Storage} {loc : Point → ℕ}
  {xs : List ℕ} {tab : CandidateTable S} {full : Slice (SiteInput S)}
  {p q : PointCertificate S T G} {fallback : SiteInput S}
  {ys : List ℝ} {j : SplitterJoin.Closed ys} {z : Joined Ptr}
  {a : JoinQuery j p q (chainRecord S fallback)} {l r : TreeSplitter.Open ℝ} {x : ℝ} {i : ℕ}

theorem immediate_marks (win : Window heap loc full xs)
    (keys : ys=full.items.map (fun u => u.p.1))
    (a : JoinQuery j p q (chainRecord S fallback)) :
    Marks ys.length (row xs) (evaluate heap (some p.right) (some q.left)) a.colors := by
  have size : ys.length=full.size := by rw [keys,List.length_map,Slice.length_items]
  intro i hi
  cases i with
  | zero => simp [evaluate,row,ProtectedColoring.inspect]
  | succ i =>
    rcases lt_or_ge i full.size with lt|ge
    · obtain ⟨addr,eq,read_,_⟩ := win.read lt
      have h : i<ys.length := by omega
      have key : ys[i]=(full.get i lt).p.1 := by
        simp only [keys,List.getElem_map,full.atIndex i lt]
      have point : chainRecord S fallback ys[i]=full.get i lt := by
        rw [key]
        let u := full.get i lt
        exact SiteInput.unique ((siteKeys_rows fallback u.p u.p).lookup u.ray.vertex ⟨le_rfl,le_rfl⟩)
      rw [eq,a.bits i h,point]
      simp only [evaluate,read_,Option.map_some,Option.getD_some]
      change (full.get i lt).test (some p.right) (some q.left)=_
      rw [SiteInput.test_eq]
      simp only [siteRed,siteBlue,Option.mem_def,Option.some.injEq,exists_eq_left']
    · have at_ : row xs (i+1)=.high := by rw [show i=xs.length by have := win.length;omega,row_final]
      rw [at_]
      have := a.colors.beforeBlue.isLt
      have := a.colors.redEnd.isLt
      simp [evaluate,ProtectedColoring.inspect]
      omega

theorem split_rank (said : a.answer=.split l x r)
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
