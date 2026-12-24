module
public import DCH.Unified.Merger.DisjointCoreCreate.Contact
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Set Overlay
namespace Bridge

variable {a u v b e : Point} {S T : Finset Point}

theorem rising (au : Adjacent (upperVertices S) a u) (vb : Adjacent (upperVertices T) v b)
    (xa : e.1 ∈ Ioo a.1 u.1) (xb : e.1 ∈ Ioo v.1 b.1)
    (ya : e.2 = edgeHeight a u e.1) (yb : e.2 = edgeHeight v b e.1)
    (ord : edgeSlope a u < edgeSlope v b) : MergerInit.Rising a u v b := by
  have eq : MergerInit.abscissa ⟨a,u⟩ ⟨v,b⟩ = e.1 := by
    apply (div_eq_iff (sub_ne_zero.mpr ord.ne)).mpr
    dsimp only [Edge.intercept]
    unfold edgeHeight at ya yb
    linarith
  apply (MergerInit.rising_iff ⟨a,u⟩ ⟨v,b⟩ au.2.2.1 vb.2.2.1).mpr
  rw [eq]
  exact ⟨ord,xa.1,xa.2,xb⟩

theorem meeting (au : Adjacent (upperVertices S) a u) (vb : Adjacent (upperVertices T) v b)
    (rise : MergerInit.Rising a u v b) :
    ∃ e : Point, e.1 ∈ Ioo a.1 u.1 ∧ e.1 ∈ Ioo v.1 b.1 ∧
      e.2 = edgeHeight a u e.1 ∧ e.2 = edgeHeight v b e.1 ∧ edgeSlope a u < edgeSlope v b := by
  let z := MergerInit.abscissa ⟨a,u⟩ ⟨v,b⟩
  obtain ⟨ord,ha,hu,hv,hb⟩ :=
    (MergerInit.rising_iff ⟨a,u⟩ ⟨v,b⟩ au.2.2.1 vb.2.2.1).mp rise
  refine ⟨(z,edgeHeight a u z),⟨ha,hu⟩,⟨hv,hb⟩,rfl,?_,ord⟩
  have eq : z * (edgeSlope a u - edgeSlope v b) = (Edge.mk v b).intercept -
      (Edge.mk a u).intercept := div_mul_cancel₀ _ (sub_ne_zero.mpr ord.ne)
  change edgeHeight a u z = edgeHeight v b z
  dsimp only [Edge.intercept] at eq
  unfold edgeHeight
  linarith

theorem equalities (au : Adjacent (upperVertices S) a u) (vb : Adjacent (upperVertices T) v b)
    (xa : e.1 ∈ Ioo a.1 u.1) (xb : e.1 ∈ Ioo v.1 b.1)
    (ya : e.2 = edgeHeight a u e.1) (yb : e.2 = edgeHeight v b e.1) :
    ∃ (i : EdgeEquality S T ∅) (j : EdgeEquality T S ∅),
      i.point = e ∧ j.point = e ∧ i.l = a ∧ i.r = u ∧ j.l = v ∧ j.r = b := by
  exact ⟨⟨e,a,u,au,openSegment_subset_segment ℝ _ _
      (mem_openSegment_of_edgeHeight xa.1 xa.2 ya),xa,front vb xb yb⟩,
    ⟨e,v,b,vb,openSegment_subset_segment ℝ _ _
      (mem_openSegment_of_edgeHeight xb.1 xb.2 yb),xb,front au xa ya⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
