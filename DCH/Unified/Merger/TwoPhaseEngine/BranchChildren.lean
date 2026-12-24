module
public import DCH.Unified.Merger.TwoPhaseEngine.BranchDescent
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open DCH.Merger OracleArray Overlay
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase PerturbCmp
open TieBookWrapper (Heap)
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {u : PayloadState S} {query : PayloadQuery u a d} {s t : State} {g : Heap}
  {z : SiteData} {i : ℕ} {l r : ColumnRay.Shot} {τ : Params}

open Set

/-- The two recursive calls after resolving the physical pivot. Only an
inversion trims the overlapping child slices and inserts a band. -/
inductive Children (W : EdgeWindows S U) (a d : SiteEnd S T H) (v : SiteInput S)
    (xs ys : Slice (SiteInput S)) :
    SiteEnd S T H → SiteEnd S T H → Slice (SiteInput S) → Slice (SiteInput S) →
    List (StoredBand S T H) → ℕ → Prop
  | selected (c : PointCertificate S T H) (origin : c.origin = v.p)
      (left : a.Ordered (.selected c)) (right : (SiteEnd.selected c).Ordered d) :
      Children W a d v xs ys (.selected c) (.selected c) xs ys [] 0
  | inverted (e f : EdgeEquality S T H) (found : Discovered W a.point.1 v.p.1 d.point.1 e f) :
      Children W a d v xs ys (.equality e) (.equality f)
        (trimSlice .high e.point.1 xs).1 (trimSlice .low f.point.1 ys).1 [.inverted e f]
        ((trimSlice .high e.point.1 xs).2 + (trimSlice .low f.point.1 ys).2)

/-- Resolve an arbitrary eligible physical split. Both recursive calls have
valid geometry and strictly smaller combined budget, including when a
contact collapses one child to width zero. -/
theorem Branch.children (out : Branch z s t g (i+1) l r)
    (free : query.colors.Uncolored (i+1)) (rows : SliceRows a.point d.point u.rows)
    (points : z.inner.map (Loc.eval τ) = u.rows.items.map SiteInput.p)
    (W : EdgeWindows S U) (model : RoofSite S T U H a.point.1 d.point.1) :
    ∃ hi : i < u.rows.size, ∃ p q xs ys mid k,
      let v := u.rows.get i hi
      let left := u.rows.left (i+1) hi
      let right := u.rows.right (i+1) hi
      Children W a d v left right p q xs ys mid k ∧
      l.site.inner.map (Loc.eval τ) = left.items.map SiteInput.p ∧
      r.site.inner.map (Loc.eval τ) = right.items.map SiteInput.p ∧
      SliceRows a.point p.point xs ∧ SliceRows q.point d.point ys ∧
      MayRefine a p ∧ MayRefine q d ∧
      RoofSite S T U H a.point.1 p.point.1 ∧ RoofSite S T U H q.point.1 d.point.1 ∧
      1 + probeBudget S a.point.1 p.point.1 + probeBudget S q.point.1 d.point.1 ≤
        probeBudget S a.point.1 d.point.1 := by
  obtain ⟨hi,_,_,_,pos,un,lr,rr,lp,rp⟩ := out.geometry free rows points
  let v := u.rows.get i hi
  have vertex := v.ray.vertex
  rcases model.invert_or_select vertex (Ioo_subset_Icc_self pos) with inside|inv
  · obtain ⟨c,org,cl,cr⟩ := a.select_pivot d v (Ioo_subset_Icc_self pos) un.1 un.2 inside
    refine ⟨hi,_,_,_,_,_,_,.selected c org cl cr,lp,rp,?_,?_,.inr cl,.inr cr,
      model.restrict le_rfl cr.1.le,model.restrict cl.1.le le_rfl,?_⟩
    · rw [SiteEnd.point,org];exact lr
    · rw [SiteEnd.point,org];exact rr
    exact budget_children vertex pos (congrArg Prod.fst org).le (congrArg Prod.fst org).symm.le
  have width := pos.1.trans pos.2
  obtain ⟨x,y,sl,sr,ml,mr,lo,hi',strict,_⟩ := discoverInvertedStreak
    (upperChain_increasing S) (upperChain_increasing U) (Ioo_subset_Icc_self pos)
    (W a.point.1 v.p.1).1 (W a.point.1 v.p.1).2 (W v.p.1 d.point.1).1 (W v.p.1 d.point.1).2
    (fun x h => ⟨model.innerSpan x h,model.span h⟩)
    (model.endpoint_height a ⟨le_rfl,width.le⟩) (model.endpoint_height d ⟨width.le,le_rfl⟩) inv
  obtain ⟨e,he⟩ := (model.restrict le_rfl pos.2.le).equality_record ml
  obtain ⟨f,hf⟩ := (model.restrict pos.1.le le_rfl).equality_record mr
  subst x y
  have found : Discovered W a.point.1 v.p.1 d.point.1 e f :=
    ⟨sl,sr,⟨ml.1.1,lo⟩,⟨hi',mr.1.2⟩,strict⟩
  refine ⟨hi,_,_,_,_,_,_,.inverted e f found,lp,rp,lr.trimHigh _ lo.le,rr.trimLow _ hi'.le,
    ?_,?_,model.restrict le_rfl (lo.trans pos.2).le,model.restrict (pos.1.trans hi').le le_rfl,
    budget_children vertex pos lo.le hi'.le⟩
  · rcases ml.1.1.eq_or_lt with eq|lt
    · exact .inl eq
    exact .inr ⟨lt,by cases a <;> trivial⟩
  rcases mr.1.2.eq_or_lt with eq|lt
  · exact .inl eq
  exact .inr ⟨lt,by cases d <;> trivial⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
