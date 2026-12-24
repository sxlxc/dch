module

public import DCH.Merger.ReestablishOpenEnds
public import DCH.Merger.ReestablishConsumedSelections
import Mathlib.Tactic

/-! Two separate open reports surround the complete reverse core. Their
two equality columns separate all edited selections of the two repairs. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S V T U : Finset Point} {G K : Finset Shortcut} {table : CandidateTable V} {rows : CandidateTable T}
local notation "B" => SiteBand S T G
local notation "E" => EdgeEquality S T G

namespace SiteBand

theorem Fused.twin_core {F : List B} {lo hi x y : ℝ} {f g : E} (s : Fused U lo hi F) (left : .reversed (.cut x) (.equality f)∈F)
    (right : .reversed (.equality g) (.cut y)∈F) :
    f.point.1≤g.point.1 ∧ F=.reversed (.cut x) (.equality f)::(F.filter (fun b => !b.fringe)++[.reversed (.equality g) (.cut y)]) := by
  obtain ⟨tail,rfl⟩ := s.left_open_shape left
  have next : Tiling U f.point.1 hi tail := by cases s.tiling; assumption
  have hit : .reversed (.equality g) (.cut y)∈tail := (List.mem_cons.mp right).resolve_left (by simp)
  have le := (next.restrictions _ hit).2.1
  obtain ⟨mid,rfl⟩ := next.last_of_column hit ((s.ends _ right).2 rfl)
  have pre := s.precedes_last (front:=.reversed (.cut x) (.equality f)::mid) rfl
  have clear : mid.filter (fun b => !b.fringe)=mid := List.filter_eq_self.mpr (fun z mz => by
    have l := s.follows_first (List.mem_append_left _ mz)
    have r := (pre z (List.mem_cons_of_mem _ mz)).2
    simp only [fringe,l,r,Bool.or_self,Bool.not_false])
  refine ⟨le,?_⟩
  change @Eq (List B) _ (SiteBand.reversed (.cut x) (.equality f)::((mid++[SiteBand.reversed (.equality g) (.cut y)]).filter (fun b => !b.fringe)++_))
  rw [List.filter_append,clear]
  simp [fringe,leftCut,rightCut]

theorem fuse_twins {src : List B} {lo hi x y : ℝ} {f g : E} (s : Fused U lo hi (fuse src))
    (left : .reversed (.cut x) (.equality f)∈fuse src) (right : .reversed (.equality g) (.cut y)∈fuse src) (a b : E) :
    fuse ([.reversed (.equality a) (.cut x)]++src++[.reversed (.cut y) (.equality b)])=
      .reversed (.equality a) (.equality f)::((fuse src).filter (fun z => !z.fringe)++[.reversed (.equality g) (.equality b)]) := by
  have shape := (s.twin_core left right).2
  have tail := fuse_right_open src s g b (front:=.reversed (.cut x) (.equality f)::(fuse src).filter (fun z => !z.fringe)) shape
  change put (.reversed (.equality a) (.cut x)) (fuse (src++[.reversed (.cut y) (.equality b)]))=_
  rw [tail]; rfl

end SiteBand

namespace Historical

theorem ClosedOpen.selected_column {v : SpliceView} {d : Bool} {i j : EdgeEquality S V G} {m : OwnedMargin (K:=K) table i j} {f : E} {oldF oldR : Finset Point} {lo hi : ℝ}
    (out : ClosedOpen v m d f rows oldF oldR lo hi) {z : Point} (chosen : z∈out.selected) :
    if d then f.point.1<z.1 else z.1<f.point.1 := by
  obtain ⟨c,mem,eq⟩ := Finset.mem_image.mp (out.kept chosen)
  have stored := (out.ready.selection_iff c).mp mem
  rcases out with ⟨outside,_,ready,_,_,_,_,_,_⟩
  cases d <;> cases ready with | reverse e f a b l r cells more =>
    cases more
    simp only [Opposite.ends,Finset.mem_insert,reduceCtorEq,false_or,Finset.union_empty] at stored
    have extent := cells.record_range (.selected c) stored
    first
    | exact (congrArg Prod.fst eq).symm.trans_lt ((lt_of_le_of_ne extent.2 (b.no_vertex c.rays.vertex)).trans_eq (congrArg Prod.fst r))
    | exact (congrArg Prod.fst l).symm.trans_lt ((lt_of_le_of_ne extent.1 (a.no_vertex c.rays.vertex).symm).trans_eq (congrArg Prod.fst eq))

end Historical
end DCH.Merger
