module

public import DCH.Merger.Machine.ScanPivotDynamicJoined
import Mathlib.Tactic

/-! Derive the exact joined addresses from the two edge contacts of consume_join. The equality uses the geometric split of the upper chain and the original frame. It is not a rank search. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


namespace Gaps
open Dynamic TreeSplitter Reestablish

variable {V S T : Finset Point} {G : Finset Shortcut}
  {source_ : CandidateTable V} {tab : CandidateTable S}
  {v : SpliceView} {lo hi : Point} {a b : PointCertificate V T G}
  {e g : EdgeEquality V T G}
  {L : Archived source_ (.selected a) (.equality e)}
  {R : Archived source_ (.equality g) (.selected b)}
  {p q : PointCertificate S T G} {x : ℝ} {finger : Cursor (UpperChain (discretize T G)) x}
  {ready : HeldSites tab (.selected p) (.selected q)} {time : ℕ}

theorem keys (edit : v.Valid V S) (left : v.leftEnd=some lo) (right : v.rightEnd=some hi)
    (L : Archived source_ (.selected a) (.equality e))
    (R : Archived source_ (.equality g) (.selected b))
    (low : e.point.1∈Set.Ioo lo.1 v.old.1) (high : g.point.1∈Set.Ioo v.old.1 hi.1)
    (tab : CandidateTable S) :
    let full := tab.joinSlice L.saved.rows.first (L.saved.rows.size+v.fresh.length+R.saved.rows.size)
    CandidateFrame tab a.origin b.origin full ∧
    (OpenBoundary.window L).block.items++v.fresh.map Prod.fst++(OpenBoundary.window R).block.items=
      full.items.map (fun u => u.p.1) := by
  have pe : a.origin.1<e.point.1 := L.valid.2.1.1
  have fq : g.point.1<b.origin.1 := R.valid.2.1.1
  have gap := low.2.trans high.1
  have pl := edit.left_target_covers left a.rays.vertex (pe.trans low.2)
  have rq := edit.right_target_covers right b.rays.vertex (high.1.trans fq)
  have parts := edit.join_parts left right a.origin.1 e.point.1 g.point.1 b.origin.1 pl low.1 low.2 high.1 high.2 rq
  let l := OpenBoundary.window L
  let r := OpenBoundary.window R
  have key : l.block.items++v.fresh.map Prod.fst++r.block.items=siteKeys S a.origin b.origin := by
    have eq := congrArg (List.map Prod.fst) parts
    simp only [List.map_append,closedPart_keys] at eq
    rw [l.keys,r.keys]
    exact eq.symm
  have ls : l.block.items.length=L.saved.rows.size := l.block.ends.size_ok.symm.trans l.size
  have rs : r.block.items.length=R.saved.rows.size := r.block.ends.size_ok.symm.trans r.size
  have hcount := congrArg List.length key
  simp only [List.length_append,List.length_map,ls,rs] at hcount
  obtain ⟨rows,frame⟩ := CandidateTable.joinSlice_spec (p:=a.origin) edit left L.saved.rows L.valid.1 L.frame
    a.rays.vertex pl pe.le (q:=b.origin) (pe.trans (gap.trans fq)).le R.saved.rows.size hcount tab
  refine ⟨frame,?_⟩
  rw [key,←closedPart_keys,←rows.points,List.map_map]
  rfl

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
