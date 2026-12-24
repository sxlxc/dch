module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreWindowPolynomial
import Mathlib.Tactic

/-! Residual and forward distance for ray intersection with a homogeneous edge. Both are affine, including for rays at an extreme vertex. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}

def residual (r : Probe) (p : Point) := match r.slope with
  | none => p.1-r.origin.1
  | some m => p.2-r.lineY m p.1

def forward (r : Probe) (p : Point) := match r.slope with
  | none => p.2-r.origin.2
  | some _ => if r.right then p.1-r.origin.1 else r.origin.1-p.1

def blend (u v : ℝ) (p q : Point) : Point :=
  (u*p.1+v*q.1,u*p.2+v*q.2)

theorem accepts : r.On p ↔ residual r p=0 ∧ 0≤forward r p := by
  rw [←r.accept_iff]
  cases h : r.slope <;> cases d : r.right <;>
    simp [Probe.accept,residual,forward,h,d,sub_eq_zero,sub_nonneg]

theorem residual_affine (r : Probe) (p q : Point) (sum : u+v=1) :
    residual r (blend u v p q)=u*residual r p+v*residual r q := by
  cases h : r.slope with
  | none =>
    simp only [residual,blend,h]
    linear_combination r.origin.1*sum
  | some m =>
    simp only [residual,blend,h,Probe.lineY]
    linear_combination (r.origin.2-m*r.origin.1)*sum

theorem forward_affine (r : Probe) (p q : Point) (sum : u+v=1) :
    forward r (blend u v p q)=u*forward r p+v*forward r q := by
  cases h : r.slope with
  | none =>
    simp only [forward,blend,h]
    linear_combination r.origin.2*sum
  | some m =>
    cases d : r.right <;> simp [forward,blend,h,d]
    · linear_combination -r.origin.1*sum
    · linear_combination r.origin.1*sum

theorem segment (valid : e.Valid) (on : e.On z) :
    ∃u v : ℝ,0≤u ∧ 0≤v ∧ u+v=1 ∧ z=blend u v e.l e.r := by
  rcases valid with lt|same
  · obtain ⟨u,v,hu,hv,sum,b⟩ := chord_graph lt on.1
    have eq : (z.1,edgeHeight e.l e.r z.1)=blend u v e.l e.r := b.symm
    exact ⟨u,v,hu,hv,sum,(show z=(z.1,edgeHeight e.l e.r z.1) from Prod.ext rfl on.2).trans eq⟩
  have hx := on.1.2
  rw [←same] at hx
  exact ⟨1,0,by norm_num,le_rfl,by norm_num,by simpa [blend] using Edge.at_left on (le_antisymm hx on.1.1)⟩

theorem on_blend (valid : e.Valid) (lo : 0≤u) (hi : 0≤v) (sum : u+v=1) :
    e.On (blend u v e.l e.r) := by
  have edge := Edge.on_right valid
  simp only [Edge.On,blend,edgeHeight,mem_Icc] at edge ⊢
  refine ⟨⟨?_,?_⟩,?_⟩
  · linear_combination v*edge.1.1-e.l.1*sum
  · linear_combination u*edge.1.1+e.r.1*sum
  linear_combination v*edge.2+(e.l.2-edgeSlope e.l e.r*e.l.1)*sum

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
