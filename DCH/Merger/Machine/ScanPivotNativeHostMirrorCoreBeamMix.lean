module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamAffine
import Mathlib.Tactic

/-! Homogeneous coordinates at a strict crossing. The squared determinant keeps the scale positive in either orientation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}

def mix (a b : HPoint) (x y : ℝ) : HPoint :=
  let d := x*b.d-y*a.d
  ⟨(x*b.x-y*a.x)*d,(x*b.y-y*a.y)*d,d*d⟩

structure Weights (r : Probe) (e : Edge) (a b : HPoint) (x y c : ℝ) : Prop where
  left : a.At e.l
  right : b.At e.r
  pos : 0<c
  l : x=residual r e.l*(a.d*c)
  h : y=residual r e.r*(b.d*c)

theorem Weights.cross (w : Weights r e a b x y c) :
    x*y<0 ↔ residual r e.l*residual r e.r<0 := by
  have pos := mul_pos (mul_pos w.left.1 w.pos) (mul_pos w.right.1 w.pos)
  rw [w.l,w.h,mul_mul_mul_comm,←zero_mul ((a.d*c)*(b.d*c)),mul_lt_mul_iff_left₀ pos,zero_mul]

theorem Weights.accurate (w : Weights r e a b x y c) (strict : x*y<0)
    (valid : e.Valid) (at_ : e.On z) (same : residual r z=0) :
    (mix a b x y).At z := by
  have diff : residual r e.l≠residual r e.r := by
    intro eq
    have neg := w.cross.mp strict
    rw [eq] at neg
    exact (mul_self_nonneg _).not_gt neg
  have den : x*b.d-y*a.d≠0 := by
    rw [w.l,w.h,show residual r e.l*(a.d*c)*b.d-residual r e.r*(b.d*c)*a.d=
      (residual r e.l-residual r e.r)*(a.d*c*b.d) by ring]
    exact mul_ne_zero (sub_ne_zero.mpr diff) (mul_pos (mul_pos w.left.1 w.pos) w.right.1).ne'
  obtain ⟨u,v,_,_,sum,hz⟩ := segment valid at_
  rw [hz,residual_affine _ _ _ sum] at same
  have lo : -residual r e.r=u*(residual r e.l-residual r e.r) := by
    linear_combination residual r e.r*sum-same
  have hi : residual r e.l=v*(residual r e.l-residual r e.r) := by
    linear_combination same-residual r e.l*sum
  have out (f : Point → ℝ) (val : f z=u*f e.l+v*f e.r) :
      x*(f e.r*b.d)-y*(f e.l*a.d)=f z*(x*b.d-y*a.d) := by
    rw [val,w.l,w.h]
    linear_combination f e.l*a.d*b.d*c*lo+f e.r*a.d*b.d*c*hi
  refine ⟨mul_self_pos.mpr den,?_,?_⟩
  · have eq := out Prod.fst (by rw [hz];rfl)
    dsimp only [mix]
    rw [w.right.2.1,w.left.2.1,eq,mul_assoc]
  have eq := out Prod.snd (by rw [hz];rfl)
  dsimp only [mix]
  rw [w.right.2.2,w.left.2.2,eq,mul_assoc]

theorem Weights.witness (w : Weights r e a b x y c) (strict : x*y<0) (valid : e.Valid) :
    ∃z,e.On z ∧ residual r z=0 ∧ (mix a b x y).At z := by
  let f := residual r e.l
  let g := residual r e.r
  let u := -g/(f-g)
  let v := f/(f-g)
  have neg : f*g<0 := w.cross.mp strict
  have diff : f≠g := fun eq => (mul_self_nonneg _).not_gt (eq ▸ neg)
  have nz := sub_ne_zero.mpr diff
  have ok : 0≤u ∧ 0≤v := by
    rcases (mul_neg_iff.mp neg) with ⟨a,b⟩|⟨a,b⟩
    · have pos : 0<f-g := by linarith
      exact ⟨div_nonneg (by linarith) pos.le,div_nonneg a.le pos.le⟩
    have lt : f-g<0 := by linarith
    exact ⟨div_nonneg_of_nonpos (by linarith) lt.le,div_nonneg_of_nonpos a.le lt.le⟩
  have sum : u+v=1 := by unfold u v;field_simp;ring
  have on_ := on_blend valid ok.1 ok.2 sum
  have same : residual r (blend u v e.l e.r)=0 := by
    rw [residual_affine _ _ _ sum]
    change u*f+v*g=0
    unfold u v
    field_simp
    ring
  exact ⟨_,on_,same,w.accurate strict valid on_ same⟩

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
