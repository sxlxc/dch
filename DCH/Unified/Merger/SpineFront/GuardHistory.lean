module
public import DCH.Unified.Merger.SpineFront.GuardRows
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Extract CutList

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x y : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc} {c z : Cut}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)
  (out : Forecast x y I J K G b flip a lo hi xs vs)

/-- A historical endpoint was an extreme point at birth. Once it disappears,
it is outside even the downward closure of the remaining lane. -/
def HistoricalTips (x : Data) (I : Inputs) (K : Finset Point) (d : Bool) : Prop :=
  ∀ᶠ τ in levels, ∀ c ∈ x.cuts d, ∀ q ∈ [c.left.point,c.right.point],
    q ∉ (x.lane d).map Loc.point →
    q.eval τ ∉ upperClosure ((painted τ I K).side d).toFinset

theorem historical_of_chords {d : Bool} (init : Chords x d) : HistoricalTips x I K d := by
  filter_upwards with τ
  intro c mc q m absent
  obtain ⟨l,r⟩ := init c mc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · exact (absent l).elim
  exact (absent r).elim

/-- Renewal can drop cuts, copy historical endpoints and introduce new
endpoints from the current lane. -/
theorem HistoricalTips.renew {d : Bool} (old : HistoricalTips x I K d)
    (same : (y.lane d).map Loc.point = (x.lane d).map Loc.point)
    (origin : ∀ c ∈ y.cuts d, ∀ q ∈ [c.left.point,c.right.point],
      q ∈ (y.lane d).map Loc.point ∨ ∃ z ∈ x.cuts d, q ∈ [z.left.point,z.right.point]) :
    HistoricalTips y I K d := by
  filter_upwards [old] with τ prior
  intro c mc q mq absent
  obtain ⟨z,mz,oldTip⟩ := (origin c mc q mq).resolve_left absent
  exact prior z mz q oldTip (by rwa [←same])

include out in
theorem Forecast.no_return {d : Bool} (history : HistoricalTips x I K d)
    (mc : c ∈ y.cuts d) {q : TaggedPoint} (mq : q ∈ [c.left.point,c.right.point])
    (now : q ∈ (y.lane d).map Loc.point) : q ∈ (x.lane d).map Loc.point := by
  obtain ⟨z,mz,_,left,right⟩ := out.cuts d c mc
  rw [left,right] at mq
  obtain ⟨τ,before,after_⟩ := (history.and out.exact).exists
  obtain ⟨geometry,src,_⟩ := after_ d
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp now
  by_contra absent
  apply before z (retained_mem.mp mz).1 _ mq absent
  apply geometry.shrink
  apply subset_upperClosure
  rw [Finset.mem_coe,List.mem_toFinset,←src]
  exact List.mem_map_of_mem mv

include post out

/-- The no-return invariant is preserved by both kinds of splice, even at
a pivot which is the defining endpoint of a cut. -/
theorem Forecast.historical {d : Bool} (edit : PerturbedEdit I K b p xs J G flip)
    (history : HistoricalTips x I K d) : HistoricalTips y J G d := by
  filter_upwards [history,out.exact,post.tests edit] with τ before after_ spec
  intro c mc q mq absent
  obtain ⟨z,mz,_,left,right⟩ := out.cuts d c mc
  rw [left,right] at mq
  by_cases old : q ∈ (x.lane d).map Loc.point
  · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp old
    have eq : v = a.pivot := by
      by_contra ne
      exact absent (List.mem_map_of_mem (out.persist mv ne))
    subst v
    have side : d = b := by
      obtain ⟨_,_,_,live,_⟩ := post.input
      exact (lane_side live.graph mv).symm.trans
        (lane_side live.graph (anchor_lane post.near (by simp : a.pivot ∈ [lo,a.pivot,hi])))
    subst d
    obtain ⟨_,tst,_⟩ := spec
    rw [show a.pivot.point.eval τ = _ from tst.old.symm]
    intro present
    have vertex : _ ∈ upperVertices ((painted τ J G).side b).toFinset :=
      inter_extremePoints_subset_extremePoints_of_subset (after_ b).1.shrink
        ⟨present,tst.valid.old_vertex⟩
    exact removed_absent tst.valid (upperVertices_subset _ vertex)
  exact fun h => before z (retained_mem.mp mz).1 q mq old ((after_ d).1.shrink h)

/-- A cut that does not own the pivot needs no condition on its endpoints.
This includes every cut when the pivot is unclipped. -/
theorem Forecast.clear_guard_rows (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs)
    (history : HistoricalTips x I K b) (clear : a.pivot.shortcut = none) :
    GuardRows y (repaired ext lo a.pivot hi vs) := by
  refine out.retained_guard_rows post edit pts ⟨?_,?_⟩
  · exact fun _ mc _ mq => out.no_return history mc mq
  intro c _ owner
  simp [clear] at owner

/-- If a surviving cut owns the pivot and its two neighbors then the
whole packet stays clipped, even if both historical endpoints are gone.
The argument also works with an adjacent live defining endpoint. -/
theorem Forecast.interior_guard_rows (edit : PerturbedEdit I K b p xs J G flip)
    (pts : vs.map Loc.point = packet flip b xs)
    (history : HistoricalTips x I K b)
    (inside : ∀ c ∈ y.cuts b, a.pivot.shortcut = some c.addr →
      (lo.shortcut = some c.addr ∨ lo.point = c.left.point) ∧
      (hi.shortcut = some c.addr ∨ hi.point = c.right.point)) :
    GuardRows y (repaired ext lo a.pivot hi vs) := by
  refine out.retained_guard_rows post edit pts ⟨?_,?_⟩
  · exact fun _ mc _ mq => out.no_return history mc mq
  intro c mc owner t mt
  obtain ⟨loHit,hiHit⟩ := inside c mc owner
  obtain ⟨_,_,_,span⟩ := out.span
  obtain ⟨τ,model,pad⟩ := (out.exact.and (TieBookWrapper.padded edit.pivot.2.2.2 G)).exists
  obtain ⟨geom,src,own⟩ := model b
  have inc := (BaseChain.of_canonical (pad.legal.side_canonical b)).increasing
  rw [←src,List.pairwise_map] at inc
  have vert (q) (m : q ∈ y.lane b) : q.eval τ ∈ upperVertices ((painted τ J G).side b).toFinset := by
    rw [←mem_upperChain,←pad.legal.side_canonical,←src]
    exact List.mem_map_of_mem m
  have ml : lo ∈ y.lane b := by simp [span]
  have mh : hi ∈ y.lane b := by simp [span]
  have mem : t ∈ y.lane b := by simp [span,mt]
  let k : Shortcut := ⟨c.left.eval τ,c.right.eval τ,geom.valid c mc⟩
  have ev : c.symbolic.evalOption τ = some k := by
    rw [SymbolicCreate.SymShortcut.evalOption,dite_eq_left
      (show (c.symbolic.left.eval τ).1 < (c.symbolic.right.eval τ).1 from geom.valid c mc)]
    rfl
  have weak (q : Loc) (m : q ∈ y.lane b) (hit : q.shortcut = some c.addr) :
      k.height (q.eval τ).1 ≤ (q.eval τ).2 := by
    obtain ⟨j,eq,lt⟩ := (own q m c mc).mp hit
    obtain rfl := Option.some.inj (ev.symm.trans eq)
    exact lt.le
  obtain ⟨_,_,toRight,fromLeft,_⟩ := gap_bounds span inc
  refine (own _ mem c mc).mpr ⟨k,ev,SpliceView.above_intermediate k
    (fromLeft _ (List.mem_append_left _ mt)) (toRight _ (List.mem_cons_of_mem _ mt))
    (vert _ ml).1 (vert _ mh).1 (vert _ mem) ?_ ?_⟩
  · rcases loHit with hit|tip
    · exact weak _ ml hit
    have eq : lo.eval τ = k.left := congrArg (TaggedPoint.eval τ) tip
    simp [eq,Shortcut.height]
  rcases hiHit with hit|tip
  · exact weak _ mh hit
  have eq : hi.eval τ = k.right := congrArg (TaggedPoint.eval τ) tip
  rw [eq,Shortcut.height,edgeSlope,div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')]
  exact le_of_eq (by ring)

end DCH.Unified.Merger.SpineFront
