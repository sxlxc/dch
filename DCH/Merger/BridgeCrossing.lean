module

public import DCH.Merger.FarBypass
public import DCH.Merger.Equality
import Mathlib.Tactic

/-! # Finding an actual boundary equality below a mixed union edge

On the shared horizontal domain compare the two continuous upper roofs.
If their ordering at the first or last common column already points
outward, the equality lies on a vertical end ray at that column.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical

private theorem span_limits {S : Finset Point} {p : Point} (hp : p ∈ upperClosure S) :
    ∃ a b : ℝ, (∀ x, Spans (UpperChain S) x ↔ x ∈ Icc a b) ∧
      ∀ x, InnerSpan (UpperChain S) x ↔ x ∈ Ioo a b := by
  obtain ⟨⟨q,hq,_⟩,_⟩ := (closure_iff_roof.mp hp).1
  let L := UpperChain S
  have ne : L ≠ [] := List.ne_nil_of_mem hq
  let a := L.head ne
  let b := L.getLast ne
  have ha : a ∈ L := List.head_mem _
  have hb : b ∈ L := List.getLast_mem _
  have weak : L.Pairwise (fun p q => p.1 ≤ q.1) := (upperChain_increasing S).imp (fun lt => lt.le)
  have lo (q : Point) (hq : q ∈ L) := weak.rel_head_of_rel_head_head hq le_rfl
  have hi (q : Point) (hq : q ∈ L) := weak.rel_getLast_of_rel_getLast_getLast hq le_rfl
  refine ⟨a.1,b.1,fun x => ?_,fun x => ?_⟩
  · refine ⟨fun ⟨⟨l,hl,lx⟩,r,hr,xr⟩ => ⟨(lo _ hl).trans lx,xr.trans (hi _ hr)⟩,?_⟩
    exact fun ⟨l,r⟩ => ⟨⟨a,ha,l⟩,b,hb,r⟩
  · refine ⟨fun ⟨⟨l,hl,lx⟩,r,hr,xr⟩ => ⟨(lo _ hl).trans_lt lx,xr.trans_le (hi _ hr)⟩,?_⟩
    exact fun ⟨l,r⟩ => ⟨⟨a,ha,l⟩,b,hb,r⟩

private theorem roof_frontier {S : Finset Point} {x : ℝ} (h : Spans (UpperChain S) x) :
    (x,roof (UpperChain S) x) ∈ upperHull S :=
  (upperHull_iff_graph_or_ray _).mpr (.inl ((graph_roof (upperChain_increasing S) _).mpr ⟨h,rfl⟩))

/-- Oppositely ordered boundary columns of two upper closures enclose a
common boundary point whenever the horizontal domains overlap in the slab. -/
theorem crossing_from_dominance {A B : Finset Point} {l p : Point}
    (left : l ∈ upperClosure B) (right : p ∈ upperClosure A)
    (leftTop : ∀ y, (l.1,y) ∈ upperClosure A → y ≤ l.2)
    (rightTop : ∀ y, (p.1,y) ∈ upperClosure B → y ≤ p.2)
    (common : ∃ x ∈ Icc l.1 p.1, Spans (UpperChain A) x ∧ Spans (UpperChain B) x) :
    ∃ q : Point, q.1 ∈ Icc l.1 p.1 ∧ q ∈ upperHull A ∧ q ∈ upperHull B := by
  obtain ⟨al,ar,asp,aint⟩ := span_limits right
  obtain ⟨bl,br,bsp,bint⟩ := span_limits left
  obtain ⟨x,hx,ax,bx⟩ := common
  let u := max l.1 al
  let v := min p.1 br
  let f := roof (UpperChain A)
  let g := roof (UpperChain B)
  have px := (asp _).mp (closure_iff_roof.mp right).1
  have lx := (bsp _).mp (closure_iff_roof.mp left).1
  have ux : u ≤ x := max_le hx.1 ((asp _).mp ax).1
  have xv : x ≤ v := le_min hx.2 ((bsp _).mp bx).2
  have uv := ux.trans xv
  have ua : al ≤ u := le_max_right ..
  have ul : l.1 ≤ u := le_max_left ..
  have vp : v ≤ p.1 := min_le_left ..
  have vb : v ≤ br := min_le_right ..
  have shared {w : ℝ} (hw : w ∈ Icc u v) : Spans (UpperChain A) w ∧ Spans (UpperChain B) w :=
    ⟨(asp _).mpr ⟨ua.trans hw.1,hw.2.trans (vp.trans px.2)⟩,
      (bsp _).mpr ⟨lx.1.trans (ul.trans hw.1),hw.2.trans vb⟩⟩
  have su := shared ⟨le_rfl,uv⟩
  have sv := shared ⟨uv,le_rfl⟩
  by_cases early : g u < f u
  · have equalA : u=al := by
      rcases max_cases l.1 al with ⟨leq,_⟩ | ⟨aeq,_⟩
      · have top : f u ≤ l.2 := by
          have mem : (u,f u) ∈ upperClosure A := closure_iff_roof.mpr ⟨su.1,le_rfl⟩
          rw [show u = l.1 from leq] at mem ⊢
          exact leftTop _ mem
        have lbnd := (closure_iff_roof.mp left).2
        change l.2 ≤ g l.1 at lbnd
        exact (early.not_ge (top.trans (by simpa only [show u = l.1 from leq] using lbnd))).elim
      · exact aeq
    refine ⟨(u,g u),⟨ul,uv.trans vp⟩,(upperHull_iff_graph_or_ray _).mpr (.inr ?_),roof_frontier su.2⟩
    exact ⟨su.1,fun h => (aint u |>.mp h).1.ne equalA.symm,early.le⟩
  by_cases late : f v < g v
  · have equalB : v=br := by
      rcases min_cases p.1 br with ⟨peq,_⟩ | ⟨beq,_⟩
      · have py := (closure_iff_roof.mp right).2
        change p.2 ≤ f p.1 at py
        have mem : (v,g v) ∈ upperClosure B := closure_iff_roof.mpr ⟨sv.2,le_rfl⟩
        have eq : v = p.1 := peq
        rw [eq] at mem late
        exact (late.not_ge ((rightTop _ mem).trans py)).elim
      · exact beq
    refine ⟨(v,f v),⟨ul.trans uv,vp⟩,roof_frontier sv.1,(upperHull_iff_graph_or_ray _).mpr (.inr ?_)⟩
    exact ⟨sv.2,fun h => (bint v |>.mp h).2.ne equalB,late.le⟩
  let diff := fun x => f x-g x
  have cont : Continuous diff := (roof_continuous (upperChain_increasing A)).sub (roof_continuous (upperChain_increasing B))
  have bounds : 0 ∈ Icc (diff u) (diff v) := ⟨sub_nonpos.mpr (le_of_not_gt early),sub_nonneg.mpr (le_of_not_gt late)⟩
  obtain ⟨w,hw,eq⟩ := intermediate_value_Icc uv cont.continuousOn bounds
  have fg : f w = g w := sub_eq_zero.mp eq
  obtain ⟨ha,hb⟩ := shared hw
  exact ⟨(w,f w),⟨ul.trans hw.1,hw.2.trans vp⟩,roof_frontier ha,fg ▸ roof_frontier hb⟩

/-- Every mixed union edge spans a genuine equality of the two full hull
boundaries when their horizontal domains overlap, including side rays. -/
theorem bridge_spans_crossing {A B : Finset Point} {l r : Point}
    (edge : Adjacent (upperVertices (A ∪ B : Finset Point)) l r)
    (lb : l ∈ B) (ra : r ∈ A)
    (overlap : ∃ x, Spans (UpperChain A) x ∧ Spans (UpperChain B) x) :
    ∃ e : Point, e.1 ∈ Icc l.1 r.1 ∧ e ∈ upperHull A ∧ e ∈ upperHull B := by
  have left := subset_upperClosure B lb
  have right := subset_upperClosure A ra
  have subA : upperClosure A ⊆ upperClosure (A ∪ B : Finset Point) := upperClosure_mono
    (show (↑A : Set Point) ⊆ ↑(A ∪ B : Finset Point) from Finset.subset_union_left)
  have subB : upperClosure B ⊆ upperClosure (A ∪ B : Finset Point) := upperClosure_mono
    (show (↑B : Set Point) ⊆ ↑(A ∪ B : Finset Point) from Finset.subset_union_right)
  apply crossing_from_dominance left right (fun _ h => upperVertex_top edge.1 (subA h))
    (fun _ h => upperVertex_top edge.2.1 (subB h))
  obtain ⟨x,ax,bx⟩ := overlap
  have lspan := (closure_iff_roof.mp left).1
  have rspan := (closure_iff_roof.mp right).1
  by_cases before : x < l.1
  · obtain ⟨a,ha,lt⟩ := ax.1
    exact ⟨l.1,⟨le_rfl,edge.2.2.1.le⟩,⟨⟨a,ha,lt.trans before.le⟩,
      rspan.2.imp (fun p h => ⟨h.1,edge.2.2.1.le.trans h.2⟩)⟩,lspan⟩
  by_cases after : r.1 < x
  · obtain ⟨b,hb,gt⟩ := bx.2
    exact ⟨r.1,⟨edge.2.2.1.le,le_rfl⟩,rspan,
      lspan.1.imp (fun p h => ⟨h.1,h.2.trans edge.2.2.1.le⟩),b,hb,after.le.trans gt⟩
  exact ⟨x,⟨le_of_not_gt before,le_of_not_gt after⟩,ax,bx⟩

theorem crossing_before_outside {A B : Finset Point} {l p : Point}
    (left : l ∈ upperVertices (A ∪ B : Finset Point)) (lb : l ∈ B)
    (inside : p ∈ upperClosure A) (outside : p ∉ upperClosure B)
    (common : ∃ x ∈ Icc l.1 p.1, Spans (UpperChain A) x ∧ Spans (UpperChain B) x) :
    ∃ q : Point, q.1 ∈ Icc l.1 p.1 ∧ q ∈ upperHull A ∧ q ∈ upperHull B := by
  refine crossing_from_dominance (subset_upperClosure _ lb) inside (fun _ h => upperVertex_top left ?_)
    (fun y hy => le_of_not_gt (fun lt => outside ?_)) common
  · exact upperClosure_mono
      (show (↑A : Set Point) ⊆ ↑(A ∪ B : Finset Point) from Finset.subset_union_left) h
  · obtain ⟨z,hz,hc⟩ := hy
    exact ⟨z,lt.le.trans hz,hc⟩

end DCH.Merger
