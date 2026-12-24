module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.GuardTraces
public import DCH.Merger.FaceCover
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open scoped Classical

namespace Seek
variable {τ : Params} {x : Data} {A : Inputs} {b : Bool} {v : Loc}
open Overlay Historical Set Init
variable {V : Finset Point} {H : Finset Shortcut} {k : Shortcut} {a u p z : Point}

/-- The first clipped vertex follows the left guard on an original edge.
The right guard bounds the other end of the active cutting line. -/
structure Hidden (V : Finset Point) (H : Finset Shortcut) (k : Shortcut) (a u p z : Point) : Prop where
  mem : k ∈ H
  apart : (H : Set Shortcut).PairwiseDisjoint (fun t => t.extent (upperClosure V))
  edge : Adjacent (upperVertices V) a u
  tip : p ∈ upperVertices V
  east : z ∈ upperVertices V
  guardBelow : a.2 ≤ k.height a.1
  rightBelow : z.2 ≤ k.height z.1
  nextAbove : k.height u.1 < u.2
  above : k.height p.1 < p.2
  before : u.1 ≤ p.1
  after_ : p.1 < z.1

theorem clear_vertex (dir : BareDirection τ A x b) (ok : A.Legal)
    (mv : v ∈ x.lane b) (clear : v.shortcut = none) :
    v.eval τ ∈ ClippedChain (A.side b).toFinset (x.family τ b) := by
  apply SourceFace.real_mem (vertex_of_lane dir ok mv)
  intro k mk
  obtain ⟨cut,mc,ev⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
  by_contra! lt
  have bad := (dir.owners _ mv cut mc).mpr ⟨_,ev,lt⟩
  simp [clear] at bad

structure CutFaces (V : Finset Point) (H : Finset Shortcut) (k : Shortcut) (a u p : Point) where
  left : Point
  right : Point
  low : a.1 ≤ left.1
  high : left.1 < u.1
  past : p.1 < right.1
  leftHeight : left.2 = k.height left.1
  rightHeight : right.2 = k.height right.1
  onEdge : left.2 = edgeHeight a u left.1
  leftMem : left ∈ clippedRegion (upperClosure V) H
  rightMem : right ∈ clippedRegion (upperClosure V) H
  extent : k.extent (upperClosure V) = Icc left.1 right.1

private theorem chord_strict (k : Shortcut) {a b : Point} {x : ℝ}
    (hx : x ∈ Ioo a.1 b.1) (ha : k.height a.1 ≤ a.2) (hb : k.height b.1 ≤ b.2)
    (strict : k.height a.1 < a.2 ∨ k.height b.1 < b.2) :
    k.height x < edgeHeight a b x := by
  let u := (b.1-x)/(b.1-a.1)
  let v := (x-a.1)/(b.1-a.1)
  have den := sub_pos.mpr (hx.1.trans hx.2)
  have hu : 0 < u := div_pos (sub_pos.mpr hx.2) den
  have hv : 0 < v := div_pos (sub_pos.mpr hx.1) den
  have sum : u+v = 1 := by dsimp [u,v];field_simp;ring
  have col : u*a.1+v*b.1 = x := by dsimp [u,v];field_simp;ring
  have ht : u*a.2+v*b.2 = edgeHeight a b x := by
    dsimp [u,v,edgeHeight,edgeSlope]
    field_simp
    ring
  have affine : k.height x = u*k.height a.1+v*k.height b.1 := by
    simp only [Shortcut.height_as_affine]
    linear_combination -edgeSlope k.left k.right * col -
      (k.left.2-edgeSlope k.left k.right*k.left.1)*sum
  rw [affine,←ht]
  rcases strict with lt|lt
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt hu) (mul_le_mul_of_nonneg_left hb hv.le)
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha hu.le) (mul_lt_mul_of_pos_left lt hv)

namespace Hidden
variable (h : Hidden V H k a u p z)
include h

theorem left_lt : a.1 < p.1 := h.edge.2.2.1.trans_le h.before

theorem faces : Nonempty (CutFaces V H k a u p) := by
  let f := fun y => edgeHeight a u y - k.height y
  have cont : Continuous f := (show Continuous (edgeHeight a u) by unfold edgeHeight; fun_prop).sub
    k.continuous_height
  have lo : f a.1 ≤ 0 := by
    simpa [f,edgeHeight] using h.guardBelow
  have hi : 0 < f u.1 := by
    have eq := (Edge.on_right (e := ⟨a,u⟩) (.inl h.edge.2.2.1)).2
    exact sub_pos.mpr (eq ▸ h.nextAbove)
  obtain ⟨l,hl,e⟩ := intermediate_value_Icc h.edge.2.2.1.le cont.continuousOn ⟨lo,hi.le⟩
  have ll : l < u.1 := hl.2.lt_of_ne fun eq => hi.ne' (eq ▸ e)
  have le : edgeHeight a u l = k.height l := sub_eq_zero.mp e
  let g := fun y => roof (UpperChain V) y - k.height y
  have gc : Continuous g := (roof_continuous (upperChain_increasing V)).sub k.continuous_height
  have gl : 0 < g p.1 := by
    exact sub_pos.mpr ((RoofSite.vertex_height h.tip).symm ▸ h.above)
  have gr : g z.1 ≤ 0 := by
    exact sub_nonpos.mpr ((RoofSite.vertex_height h.east).symm ▸ h.rightBelow)
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' h.after_.le gc.continuousOn ⟨gr,gl.le⟩
  have rr : p.1 < r := hr.1.lt_of_ne fun eq => gl.ne' (eq.symm ▸ er)
  have re : roof (UpperChain V) r = k.height r := sub_eq_zero.mp er
  have lmem : l ∈ k.extent (upperClosure V) :=
    (mem_upperClosure_over_edge (p:=(l,k.height l)) h.edge hl).mpr le.ge
  have rmem : r ∈ k.extent (upperClosure V) := by
    change (r,k.height r) ∈ upperClosure V
    rw [←re]
    exact closure_iff_roof.mpr ⟨⟨⟨p,mem_upperChain.mpr h.tip,hr.1⟩,
      z,mem_upperChain.mpr h.east,hr.2⟩,le_rfl⟩
  have domain : k.extent (upperClosure V) = Icc l r := by
    have leftRoof := (edge_roof h.edge hl).trans le
    have bound {t : ℝ} (mt : t ∈ k.extent (upperClosure V)) : t ∈ Icc l r := by
      change (t,k.height t) ∈ upperClosure V at mt
      constructor
      · by_contra! before
        have lt := chord_strict k (a:=(t,k.height t)) (b:=u) ⟨before,ll⟩ le_rfl h.nextAbove.le (.inr h.nextAbove)
        have above := (convex_upperClosure V).segment_subset mt h.edge.2.1.1
          (chord_graph (before.trans ll) ⟨before.le,ll.le⟩)
        exact lt.not_ge ((closure_iff_roof.mp above).2.trans_eq leftRoof)
      · by_contra! after_
        have lt := chord_strict k (a:=p) (b:=(t,k.height t)) ⟨rr,after_⟩ h.above.le le_rfl (.inl h.above)
        have above := (convex_upperClosure V).segment_subset h.tip.1 mt
          (chord_graph (rr.trans after_) ⟨rr.le,after_.le⟩)
        exact lt.not_ge ((closure_iff_roof.mp above).2.trans_eq re)
    have convex : Convex ℝ (k.extent (upperClosure V)) := by
      have eq : k.extent (upperClosure V) = lineDomain (upperClosure V)
          (edgeSlope k.left k.right) (k.left.2-edgeSlope k.left k.right*k.left.1) := by
        ext t
        simp [Shortcut.extent,lineDomain,k.height_as_affine]
      rw [eq]
      exact lineDomain_convex (convex_upperClosure V) _ _
    exact Set.Subset.antisymm (fun _ mt => bound mt) (convex.ordConnected.out lmem rmem)
  rw [←Shortcut.extent_survives h.mem h.apart] at lmem rmem
  exact ⟨⟨(l,k.height l),(r,k.height r),hl.1,ll,rr,rfl,rfl,le.symm,lmem,rmem,domain⟩⟩

end Hidden

namespace CutFaces

variable (F : CutFaces V H k a u p)

theorem left_on_edge : F.left = a ∨ F.left ∈ openSegment ℝ a u := by
  rcases F.low.eq_or_lt with eq|lt
  · exact .inl (Prod.ext eq.symm (by rw [F.onEdge,←eq]; simp [edgeHeight]))
  refine .inr (mem_openSegment_of_ne_left_right ?_ ?_ ?_)
  · exact fun same => lt.ne (congrArg Prod.fst same)
  · exact fun same => F.high.ne (congrArg Prod.fst same.symm)
  have hit := chord_graph (lt.trans F.high) (x:=F.left.1) ⟨lt.le,F.high.le⟩
  exact (Prod.ext rfl F.onEdge.symm : (F.left.1,edgeHeight a u F.left.1) = F.left) ▸ hit

theorem fixed_left (tip : k.left = a) (step : k.height u.1 < u.2) : F.left = a := by
  have height : k.height a.1 = a.2 := by rw [←tip]; simp [Shortcut.height]
  have same : F.left.1 = a.1 := by
    apply le_antisymm _ F.low
    by_contra! later
    have below := chord_strict k (a:=a) (b:=u) ⟨later,F.high⟩ height.le step.le (.inr step)
    exact below.ne (F.leftHeight.symm.trans F.onEdge)
  exact Prod.ext same (F.leftHeight.trans ((congrArg k.height same).trans height))

def chord (mk : k ∈ H) (before : u.1 ≤ p.1) : SupportedEdge (clippedRegion (upperClosure V) H) where
  a := F.left
  b := F.right
  slope := edgeSlope k.left k.right
  intercept := k.left.2 - edgeSlope k.left k.right*k.left.1
  ordered := (F.high.trans_le before).trans F.past
  leftMem := F.leftMem
  rightMem := F.rightMem
  leftEq := F.leftHeight.trans (k.height_as_affine _)
  rightEq := F.rightHeight.trans (k.height_as_affine _)
  supports _ m := ((mem_clippedRegion.mp m).2 k mk).trans_eq (k.height_as_affine _)

end CutFaces

end Seek

end DCH.Unified.Merger.SpineCore
