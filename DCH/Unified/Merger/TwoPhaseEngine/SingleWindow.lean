module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorCompatibility
public import DCH.Unified.Merger.TwoPhaseEngine.SingleShape
import Mathlib.Tactic

/-! A singleton edit changes which roof is higher between the two
stationary padding vertices. The old pivot lies in that interval. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor


open Set

private theorem chord_gap {l r g j : Point} (lr : l.1 < r.1)
    (hl : edgeHeight g j l.1 < l.2) (hr : edgeHeight g j r.1 < r.2)
    {x : ℝ} (hx : x ∈ Icc l.1 r.1) : edgeHeight g j x < edgeHeight l r x := by
  let δ := min (l.2 - edgeHeight g j l.1) (r.2 - edgeHeight g j r.1)
  have pos : 0 < δ := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  let k := g.2 - edgeSlope g j * g.1 + δ
  have shifted (x) : edgeSlope g j * x + k = edgeHeight g j x + δ := by
    unfold edgeHeight k
    ring
  have low : edgeSlope g j * l.1 + k ≤ l.2 := by
    rw [shifted,add_comm]
    exact le_sub_iff_add_le.mp (min_le_left ..)
  have high : edgeSlope g j * r.1 + k ≤ r.2 := by
    rw [shifted,add_comm]
    exact le_sub_iff_add_le.mp (min_le_right ..)
  have le := edgeHeight_ge_in_slab lr low high hx
  rw [shifted] at le
  exact (lt_add_of_pos_right _ pos).trans_le le

def Vacated (S V T : Finset Point) (c : ℝ) : Prop :=
  ∃ l ∈ upperVertices S, l ∉ upperClosure V ∧ l.1 < c ∧
    ∀ q : Point, q.1 ∈ Ioo l.1 c → q.2 = roof (UpperChain S) q.1 →
      q ∉ upperVertices S ∧ q ∉ upperClosure T

private theorem middle {A : List Point} {a l r z : Point}
    (ch : A = UpperChain A.toFinset) (eq : A = [a,l,r,z]) :
    Adjacent (upperVertices A.toFinset) l r := by
  have chain := BaseChain.of_canonical ch
  have band : BaseChain A.toFinset ([a] ++ l :: [r,z]) := by
    rw [←show A = [a] ++ l :: [r,z] from eq]
    exact chain
  exact (links_valid band).next_ok

private theorem deleted_middle {A B : Inputs} {a l r z h g y j n : Point}
    (ok : A.Legal) (new_ : B.Legal) (apart : Disjoint A.left.toFinset A.right.toFinset)
    (left : A.left = [a,l,r,z]) (vis : A.visible = [a,g,l,y,r,j,z])
    (right : B.right = [h,g,j,n]) :
    Vacated A.left.toFinset A.right.toFinset B.right.toFinset y.1 := by
  have lr := middle (A:=A.left) (ok.side_canonical false) left
  have gj := middle (A:=B.right) (new_.side_canonical true) right
  have vertices (v) (m : v ∈ [a,g,l,y,r,j,z]) : v ∈ upperVertices A.points := by
    rw [←mem_upperChain]
    exact (show v ∈ A.visible from vis.symm ▸ m)
  have ord : A.visible.Pairwise (fun p q => p.1 < q.1) := upperChain_increasing _
  rw [vis] at ord
  have gl : g.1 < l.1 := List.pairwise_iff_getElem.mp ord 1 2 (by simp) (by simp) (by decide)
  have ly : l.1 < y.1 := List.pairwise_iff_getElem.mp ord 2 3 (by simp) (by simp) (by decide)
  have yr : y.1 < r.1 := List.pairwise_iff_getElem.mp ord 3 4 (by simp) (by simp) (by decide)
  have rj : r.1 < j.1 := List.pairwise_iff_getElem.mp ord 4 5 (by simp) (by simp) (by decide)
  have top := vertices l (by simp)
  refine ⟨l,lr.1,?_,ly,?_⟩
  · intro m
    have away := Finset.disjoint_left.mp apart (upperVertices_subset _ lr.1)
    apply (upperVertex_iff_erase (upperVertices_subset _ top)).mp top
    exact upperClosure_mono (show A.right.toFinset ⊆ A.points.erase l from fun _ mem =>
      Finset.mem_erase.mpr ⟨fun eq => away (eq ▸ mem),Finset.mem_union_right _ mem⟩) m
  intro q hq height
  refine ⟨fun top => (hq.2.trans yr).not_ge (lr.2.2.2 _ top hq.1),?_⟩
  intro hit
  have low := (vertices g (by simp)).1
  have high := (vertices j (by simp)).1
  have hl := upperVertex_strictly_above_chord top low high gl (lr.2.2.1.trans rj)
  have hr := upperVertex_strictly_above_chord (vertices r (by simp)) low high
    (gl.trans lr.2.2.1) rj
  have range : q.1 ∈ Icc l.1 r.1 := ⟨hq.1.le,(hq.2.trans yr).le⟩
  rw [edge_roof lr range] at height
  exact (chord_gap lr.2.2.1 hl hr range).not_ge (height.symm.trans_le (upperEdge_support gj q hit))

open Rim Tie

theorem singleton_vacated (p : Point) :
    ∀ᶠ τ in levels,
      Vacated (painted τ ⟨[],[]⟩ ∅).left.toFinset (painted τ (single p) ∅).right.toFinset
        (painted τ ⟨[],[]⟩ ∅).right.toFinset (TieBookWrapper.winner τ (single p) ∅ p).1 := by
  filter_upwards [singleShape (single_legal p).1 rfl (p:=p) rfl,(single_delete p).geometry]
    with τ shape change
  obtain ⟨a,l,r,z,h,g,y,j,n,left,right,vis⟩ := shape
  simp only [painted,PosState.painted,Frame.pad,Frame.right,Ends.wrap,PhysMergerStep.single,List.nil_append,
    List.cons_append,List.map_cons,List.map_nil,List.cons.injEq,and_true] at right
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := right
  have ok := change.1.edit.result
  rw [change.1.result] at ok
  have win : TieBookWrapper.winner τ (single p) ∅ p = Tie.image τ.2 (Tie.mark ∅ true p) := by
    simp [TieBookWrapper.winner,Tie.key,Tie.leader,PhysMergerStep.single]
  rw [win]
  exact deleted_middle change.1.legal ok change.1.apart left vis (h:=_) (n:=_) rfl

end Cursor

end DCH.Unified.Merger.TwoPhaseEngine
