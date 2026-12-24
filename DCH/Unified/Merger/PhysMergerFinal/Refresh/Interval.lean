module
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.Target
import Mathlib.Tactic

/-! The active interval keeps the archived splitter rows. Any smaller
interval inherits both cursors, the lane neighbors and the roof domain. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)
open Launch (oldInner oldOuter edited family End Scanned)
open CutList
open CertRefine.Seed (Contains)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z y : SiteData}
  {back : Bool} {s v : State} {τ : Params} {i : Fin 24} {n k : ℕ}
  {pre post : List SiteData}


open Launch (StampedAt Trail)
open ContactBand (Left Right Change)
open Refine (Job Straddles)
open OracleArray Set

variable {a : Enclosed w t} {g g' : Heap} {x : SiteData}
  {l r : End w τ} {c d : Current w τ}
  {e : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}

structure Interval (a : Enclosed w t) (τ : Params) (z : SiteData) (l r : End w τ) : Prop where
  old : l.Ordered r
  left : Left (oldInner w τ) (edited w τ) l.point
  right : Right (oldInner w τ) (edited w τ) r.point
  west : (a.left.eval τ).1 < l.point.1
  east : r.point.1 < (a.right.eval τ).1
  prior : ∃ rows : Slice (SiteInput (oldInner w τ)), SliceRows l.point r.point rows ∧ z.inner.map (Loc.eval τ) = rows.items.map SiteInput.p
  chain : ChainAt (w.data.lane (!b)) τ (oldInner w τ)
  geo : TwoPhaseEngine.Second.Geometry (oldInner w τ) (edited w τ)
    (discretize (edited w τ) (family w τ)) (family w τ) l.point.1 r.point.1
  shrink : clippedRegion (upperClosure (edited w τ)) (family w τ) ⊆
    clippedRegion (upperClosure (oldOuter w τ)) (family w τ)

theorem interval (a : Enclosed w t) (mem : z ∈ stream false w.hist) :
    ∀ᶠ τ in levels, ∀ l r : End w τ, z.lo.matches τ false l → z.hi.matches τ true r →
      Interval a τ z l r := by
  filter_upwards [w.ordered,a.bounds,geometry mem] with τ data bounds geo
  obtain ⟨ctx,_,_,_,_,_,order,_⟩ := data
  obtain ⟨west,east⟩ := bounds ctx.toSlab
  obtain ⟨i,j,state,lo,ord,hi,low,high,rows,points,_⟩ :=
    Cursor.stationary_archive ctx.w.faces.part.live order.aligned mem
  obtain ⟨c,d,left,right,old⟩ := ContactBand.prior_site ctx.w.faces.part.live order.aligned mem
  have one {b : Bool} {d : BoundRec} {i j : End w τ} (u : d.matches τ b i) (v : d.matches τ b j) :=
    Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.oldGP ctx.fr.oldDis u v
  erw [one left low, one right high] at old
  intro l r ml mr
  obtain rfl : i = l := SiteEnd.column_injective (one low ml)
  obtain rfl : j = r := SiteEnd.column_injective (one high mr)
  have geom := geo i j ml mr
  refine ⟨ord,?_,?_,west.trans_le lo,hi.trans_lt east,⟨state.rows,rows,points⟩,ctx.chains _,geom,
    clippedRegion_mono ctx.fr.shrink _⟩
  · cases i with
    | selected c => exact .inl c.rays.vertex
    | equality v =>
      exact ContactBand.prior_left ctx.fr.oldGP ctx.fr.oldDis ctx.fr.shrink (geom.spans _ ⟨le_rfl,ord.1.le⟩).2 old ord.1 low
  cases j with
  | selected c => exact .inl c.rays.vertex
  | equality v =>
      exact ContactBand.prior_right ctx.fr.oldGP ctx.fr.oldDis ctx.fr.shrink (geom.spans _ ⟨ord.1.le,le_rfl⟩).2 old ord.1 high

theorem Interval.ready (arc : Interval a τ z l r)
    (pay : StampedAt a g x) (keys : x.keys = Candidate.keys x.inner)
    (ord : c.Ordered d) (low : x.lo.matches τ false c) (high : x.hi.matches τ true d)
    (left : Left (oldInner w τ) (edited w τ) c.point)
    (right : Right (oldInner w τ) (edited w τ) d.point)
    (west : l.point.1 ≤ c.point.1) (east : d.point.1 ≤ r.point.1)
    {rows : Slice (SiteInput (oldInner w τ))} (valid : SliceRows c.point d.point rows)
    (shape : x.inner.map (Loc.eval τ) = rows.items.map SiteInput.p) :
    Ready a g τ ⟨x,c,d,.fresh rows⟩ := by
  have inner : x.inner.Sublist (w.data.lane (!b)) := by
    rw [w.post.model.other]
    exact pay.inner
  refine ⟨pay,⟨ord,valid,rfl,low,high,shape,keys,pay.plain,polarity pay,inner,?_⟩,left,right,
    arc.geo.roofSite.restrict west east,?_⟩
  · intro v mv
    have hit := List.mem_map_of_mem (f:=Loc.eval τ) (show v ∈ x.inner from mv)
    rw [shape,valid.points,closedPart,List.mem_filter,decide_eq_true_eq] at hit
    exact Cursor.inner_neighbors arc.chain (inner.subset mv)
      (arc.geo.spans _ ⟨west.trans hit.2.1,hit.2.2.trans east⟩).1
  obtain ⟨_,_,_,head,_⟩ := pay.header
  unfold Straddles
  rw [Bool.not_not]
  refine ⟨_,a.west,_,a.east,?_,?_,arc.west.le.trans west,east.trans arc.east.le⟩ <;>
    simp [field,head,siteRow]

theorem Interval.raw (arc : Interval a τ z l r) {v : ℝ} (in_ : v ∈ Icc l.point.1 r.point.1)
    (below : roof (UpperChain (discretize (edited w τ) (family w τ))) v <
      roof (UpperChain (oldInner w τ)) v) :
    roof (UpperChain (edited w τ)) v < roof (UpperChain (oldInner w τ)) v := by
  let q : Point := (v,roof (UpperChain (oldInner w τ)) v)
  have on : q ∈ upperClosure (oldInner w τ) :=
    closure_iff_roof.mpr ⟨arc.geo.roofSite.innerSpan v in_,le_rfl⟩
  apply lt_of_not_ge
  intro h
  obtain ⟨⟨p,mp,lp⟩,d,md,ld⟩ := (arc.geo.spans v in_).2
  have mem : q ∈ upperClosure (edited w τ) := closure_iff_roof.mpr
    ⟨⟨⟨p,mp,lp.le⟩,d,md,ld.le⟩,h⟩
  have inside := (clipped_classification arc.geo.cuts on).1.mpr mem
  rw [←arc.geo.roofSite.clipped] at inside
  exact below.not_ge (closure_iff_roof.mp inside).2

end DCH.Unified.Merger.PhysMergerFinal.Start.Refresh
