module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Ray
import Mathlib.Tactic

/-! The two permanent guards enclose every new raw contact. This also
rules out changes to vertical exits at an extreme column. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open DisjointCoreCreate.Anchors
variable {S V T : Finset Point} {H : Finset Shortcut}
  {τ : Params} {high : Bool} {line : Line}
  {c : PointCertificate S V H} {q : PointCertificate S T H}
  {v : SpliceView} {l r p : Point}


theorem span_after (edit : v.Valid V T) (left : v.leftEnd = some l)
    (right : v.rightEnd = some r) {x : ℝ} (span : InnerSpan (UpperChain V) x) :
    InnerSpan (UpperChain T) x := by
  obtain ⟨⟨u,mu,lo⟩,d,md,hi⟩ := span
  constructor
  · by_cases eq : u = v.old
    · exact ⟨l,mem_upperChain.mpr (edit.anchor_present (.inl left)).2,
        (edit.old_left_link left).2.2.1.trans (eq ▸ lo)⟩
    exact ⟨u,mem_upperChain.mpr (Historical.retained_vertex edit (mem_upperChain.mp mu) eq),lo⟩
  by_cases eq : d = v.old
  · exact ⟨r,mem_upperChain.mpr (edit.anchor_present (.inr right)).2,
      lt_trans (eq ▸ hi) (edit.old_right_link right).2.2.1⟩
  exact ⟨d,mem_upperChain.mpr (Historical.retained_vertex edit (mem_upperChain.mp md) eq),hi⟩

theorem damage (edit : v.Valid V T) (left : v.leftEnd = some l)
    (right : v.rightEnd = some r) (before : p ∈ interior (upperClosure V))
    (after : p ∈ upperHull T) :
    p.1 ∈ Set.Ioo l.1 r.1 ∧ p.2 = roof (UpperChain T) p.1 := by
  obtain ⟨span,lt⟩ := interior_iff_roof.mp before
  have height : p.2 = roof (UpperChain T) p.1 := by
    have le := (closure_iff_roof.mp ((isClosed_upperClosure T).frontier_subset after)).2
    exact le.eq_or_lt.resolve_right (fun h => after.2
      (interior_iff_roof.mpr ⟨span_after edit left right span,h⟩))
  refine ⟨?_,height⟩
  by_contra bad
  have off : p.1 ≤ l.1 ∨ r.1 ≤ p.1 := by
    by_cases lo : l.1 < p.1
    · exact .inr (le_of_not_gt fun hi => bad ⟨lo,hi⟩)
    exact .inl (le_of_not_gt lo)
  let a := (p.1,roof (UpperChain V) p.1)
  have mem : a ∈ clippedRegion (upperClosure V) ∅ := by
    rw [mem_clippedRegion]
    exact ⟨closure_iff_roof.mpr
      ⟨⟨⟨_,span.1.choose_spec.1,span.1.choose_spec.2.le⟩,
        _,span.2.choose_spec.1,span.2.choose_spec.2.le⟩,le_rfl⟩,by simp⟩
  have now := (mem_clippedRegion.mp ((edit.guard_fiber (z:=a) left right off).mp mem)).1
  exact lt.not_ge ((closure_iff_roof.mp now).2.trans_eq height.symm)

theorem slice {lane vs : List Loc} {lo hi : Loc}
    (chain : ChainAt lane τ T)
    (cut : ∃ pre post, lane = pre ++ lo :: (vs ++ hi :: post))
    (mid : p.1 ∈ Set.Ioo (lo.eval τ).1 (hi.eval τ).1)
    (height : p.2 = roof (UpperChain T) p.1) :
    ∃ a b, (∃ pre post, lo :: (vs ++ [hi]) = pre ++ a :: b :: post) ∧
      Adjacent (upperVertices T) (a.eval τ) (b.eval τ) ∧
      p.1 ∈ Set.Ico (a.eval τ).1 (b.eval τ).1 ∧
      p.2 = edgeHeight (a.eval τ) (b.eval τ) p.1 := by
  obtain ⟨pre,post,cut⟩ := cut
  let rows := lo :: (vs ++ [hi])
  have path : lane = pre ++ rows ++ post := by simp [cut,rows]
  have ord := upperChain_increasing T
  rw [←chain.order,List.pairwise_map,path] at ord
  have span : Exact.Spans rows τ p :=
    ⟨⟨lo,List.mem_cons_self,mid.1.le⟩,hi,by simp [rows],mid.2⟩
  obtain ⟨w,eq,_,l,r⟩ := Exact.bracket_exists
    (List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.1 span
  have pair : rows = w.before ++ w.l :: w.r :: w.after_ := by
    simp [←eq,ColumnRay.Window.all,ColumnRay.Window.left,ColumnRay.Window.right]
  have edge : Adjacent (upperVertices T) (w.l.eval τ) (w.r.eval τ) :=
    DisjointCoreCreate.Bridge.Consecutive.eval
      ⟨pre++w.before,w.after_++post,by simp [path,pair]⟩ chain.order
  exact ⟨w.l,w.r,⟨_,_,pair⟩,edge,⟨l,r⟩,height.trans (edge_roof edge ⟨l,r.le⟩)⟩

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
