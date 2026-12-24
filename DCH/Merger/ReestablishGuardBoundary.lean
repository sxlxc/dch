module

public import DCH.Merger.ReestablishFixedEdge
public import DCH.Merger.ReestablishTwinShape
public import DCH.Merger.ReestablishArchive
import Mathlib.Tactic

/-! Either an inward equality remains on the new roof at its old
coordinates, or its first-phase band is open at that boundary. Both
cases use a concrete edge report and the same outside reverse margin. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T U : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V} {v : SpliceView} {l r : Point}
local notation "Old" => SiteEnd S V G
local notation "E" => EdgeEquality S T G
local notation "B" => SiteBand S T G
local notation "D" => discretize T G

def markEnd (lost : Bool) (x : ℝ) (f : E) : ReverseEnd S T G := if lost then .cut x else .equality f

inductive BoundaryCase (d : Bool) (anchor : ℝ) (guard : Point) (stream : List B) (f : E) : Bool → Prop
  | kept (same : f.point=guard) (inward : key d anchor<key d guard.1) : BoundaryCase d anchor guard stream f false
  | opened (placed : (if d then SiteBand.reversed (.equality f) (.cut guard.1) else .reversed (.cut guard.1) (.equality f))∈stream) : BoundaryCase d anchor guard stream f true

theorem BoundaryCase.report {a b p q : Old} {all : Sites table a b} {s : all.Local p q} {prior : Opposite (K:=K) tab all.bands}
    (h : FringeInput s prior v l r T) (rows : CandidateTable T) {stream : List B} (clean : SiteBand.Fused D p.point.1 q.point.1 stream)
    {d lost : Bool} {f : E} (actual : BoundaryCase d (if d then r.1 else l.1) (if d then q else p).point stream f lost) :
    Nonempty (EdgeReport s prior v l r d (if d then q else p).point.1 f rows) := by
  cases actual with
  | opened placed => exact h.open_report rows clean d _ f placed
  | kept same inward =>
    have inner : key d (if d then r.1 else l.1)<key d f.point.1 := same ▸ inward
    exact same ▸ h.fixed_report rows d f same inner

theorem BoundaryCase.tag {d lost : Bool} {anchor lo hi : ℝ} {e : EdgeEquality S V G} {f : E} {stream : List B}
    (actual : BoundaryCase d anchor e.point stream f lost) (u : Updated T U G (.equality e))
    (clean : SiteBand.Fused U lo hi stream) (model : RoofSite S T U G lo hi) (range : e.point.1∈Icc lo hi) :
    u.reverseEnd=markEnd lost e.point.1 f := by
  cases actual with
  | opened placed =>
    apply u.negative_cut model range
    cases d
    · exact (clean.tiling.restrictions _ placed).1.1
    · exact (clean.tiling.restrictions _ placed).1.2.1
  | kept same _ =>
    cases u with
    | equality _ g pt =>
      have eq : g=f := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=.equality g) (a₂:=.equality f) (congrArg Prod.fst (pt.trans same.symm)))
      exact eq ▸ rfl
    | lost _ above => exact (above.ne (same ▸ (model.frontier_height f.facing (same ▸ range)).symm)).elim

private theorem closed_stream {lo hi : ℝ} {stream : List B} (clean : SiteBand.Fused U lo hi stream)
    (left : roof (UpperChain S) lo≤roof (UpperChain U) lo) (right : roof (UpperChain S) hi≤roof (UpperChain U) hi) :
    stream.filter (fun b => !b.fringe)=stream := List.filter_eq_self.mpr (fun b mem => by
      simp only [SiteBand.fringe,clean.no_left_cut left b mem,clean.no_right_cut right b mem,Bool.or_self,Bool.not_false])

theorem BoundaryCase.left_padding {raw : List B} {lo : Point} {hi anchor : ℝ} {f outer : E} {lost : Bool}
    (edge : BoundaryCase false anchor lo (SiteBand.fuse raw) f lost) (clean : SiteBand.Fused U lo.1 hi (SiteBand.fuse raw))
    (model : RoofSite S T U G lo.1 hi) (width : lo.1≤hi) (far : roof (UpperChain S) hi≤roof (UpperChain U) hi) :
    SiteBand.fuse ([.reversed (.equality outer) (markEnd lost lo.1 f)]++raw)=
      [openBand false outer f]++(SiteBand.fuse raw).filter (fun b => !b.fringe) := by
  cases edge with
  | opened placed => exact SiteBand.fuse_left_open raw _ outer f (clean.left_open_core placed far)
  | kept same _ =>
    have eq := (model.frontier_height f.facing (by rw [same]; exact ⟨le_rfl,width⟩)).symm.trans f.height
    have sign : roof (UpperChain S) lo.1≤roof (UpperChain U) lo.1 := same ▸ eq.symm.le
    rw [closed_stream clean sign far]
    rfl

theorem BoundaryCase.right_padding {raw : List B} {hi : Point} {lo anchor : ℝ} {f outer : E} {lost : Bool}
    (edge : BoundaryCase true anchor hi (SiteBand.fuse raw) f lost) (clean : SiteBand.Fused U lo hi.1 (SiteBand.fuse raw))
    (model : RoofSite S T U G lo hi.1) (width : lo≤hi.1) (far : roof (UpperChain S) lo≤roof (UpperChain U) lo) :
    SiteBand.fuse (raw++[.reversed (markEnd lost hi.1 f) (.equality outer)])=
      (SiteBand.fuse raw).filter (fun b => !b.fringe)++[openBand true outer f] := by
  cases edge with
  | opened placed => exact SiteBand.fuse_right_open raw clean f outer (clean.right_open_core placed far)
  | kept same _ =>
    have eq := (model.frontier_height f.facing (by rw [same]; exact ⟨width,le_rfl⟩)).symm.trans f.height
    have sign : roof (UpperChain S) hi.1≤roof (UpperChain U) hi.1 := same ▸ eq.symm.le
    rw [closed_stream clean far sign,clean.append_after_closed (clean.no_right_cut sign)]
    rfl

theorem BoundaryCase.both_padding {raw : List B} {lo hi : Point} {l r : ℝ} {f g outerL outerR : E} {lostL lostR : Bool}
    (left : BoundaryCase false l lo (SiteBand.fuse raw) f lostL) (right : BoundaryCase true r hi (SiteBand.fuse raw) g lostR)
    (clean : SiteBand.Fused U lo.1 hi.1 (SiteBand.fuse raw)) (model : RoofSite S T U G lo.1 hi.1) (width : lo.1≤hi.1) :
    f.point.1≤g.point.1 ∧ SiteBand.fuse ([.reversed (.equality outerL) (markEnd lostL lo.1 f)]++raw++[.reversed (markEnd lostR hi.1 g) (.equality outerR)])=
      [openBand false outerL f]++((SiteBand.fuse raw).filter (fun b => !b.fringe)++[openBand true outerR g]) := by
  cases left with
  | kept same inner =>
    have eq := (model.frontier_height f.facing (by rw [same]; exact ⟨le_rfl,width⟩)).symm.trans f.height
    have sign : roof (UpperChain S) lo.1≤roof (UpperChain U) lo.1 := same ▸ eq.symm.le
    refine ⟨?_,congrArg (openBand false outerL f::·) (right.right_padding clean model width sign)⟩
    cases right with
    | kept other _ => exact (congrArg Prod.fst same).trans_le (width.trans_eq (congrArg Prod.fst other).symm)
    | opened placed => exact (congrArg Prod.fst same).trans_le (clean.tiling.restrictions _ placed).2.1
  | opened placed =>
    cases right with
    | opened last => exact ⟨(clean.twin_core placed last).1,SiteBand.fuse_twins clean placed last _ _⟩
    | kept same inner =>
      have eq := (model.frontier_height g.facing (by rw [same]; exact ⟨width,le_rfl⟩)).symm.trans g.height
      have sign : roof (UpperChain S) hi.1≤roof (UpperChain U) hi.1 := same ▸ eq.symm.le
      refine ⟨(clean.tiling.restrictions _ placed).2.2.2.trans_eq (congrArg Prod.fst same).symm,?_⟩
      change SiteBand.put (.reversed (.equality outerL) (.cut lo.1)) (SiteBand.fuse (raw++[.reversed (.equality g) (.equality outerR)]))=_
      rw [clean.append_after_closed (clean.no_right_cut sign)]
      have only := clean.left_open_core placed sign
      conv_lhs => rw [only]
      rfl

end DCH.Merger.Historical
