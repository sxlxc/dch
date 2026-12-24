module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamSelect
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreShadowDecode
import Mathlib.Tactic

/-! Signed residuals use only a source payload and the corresponding immediate neighbor, or the vertical case on an extreme source. The positive common factor is independent of the edge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}
variable {s t w : Mem}
open Shadow
variable {adj : Option Point} {right : Bool}

def rayOf (p : Point) (adj : Option Point) (right : Bool) : Probe :=
  ⟨p,adj.map (edgeSlope p),right⟩

def factor (p : Point) (adj : Option Point) : ℝ :=
  let q := adj.getD p
  if p.1=q.1 then 1 else (q.1-p.1)^2

def upright : E := diff (.var 6) (prod (.var 0) (.var 8))

def weight (p : Point) (adj : Option Point) : E :=
  if adj=none then upright else
    if p.1=(adj.getD p).1 then collinear else score

def basis (p : Point) (adj : Option Point) (z : HPoint) :=
  coords (ordinary p) (ordinary (adj.getD p)) z

def measured (p : Point) (adj : Option Point) (z : HPoint) :=
  (weight p adj).eval (basis p adj z)

theorem factor_pos (p : Point) (adj : Option Point) : 0<factor p adj := by
  simp only [factor];split
  · exact one_pos
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm (by assumption)))

theorem measured_at (p : Point) (adj : Option Point) (right : Bool) (at_ : a.At z) :
    measured p adj a=residual (rayOf p adj right) z*(a.d*factor p adj) := by
  cases adj with
  | none =>
    change a.x-p.1*a.d=(z.1-p.1)*(a.d*factor p none)
    simp [at_.2.1,factor,sub_mul]
  | some q =>
    by_cases same : p.1=q.1
    · simp only [measured,weight,Option.getD_some,reduceCtorEq,↓reduceIte,same]
      change a.y-p.2*a.d=(z.2-(p.2+edgeSlope p q*(z.1-p.1)))*(a.d*factor p (some q))
      simp [at_.2.2,edgeSlope,same,factor,sub_mul]
    simp only [measured,weight,Option.getD_some,reduceCtorEq,↓reduceIte,same]
    change ((a.y-p.2*a.d)*(q.1-p.1)-(q.2-p.2)*(a.x-p.1*a.d))*(q.1-p.1)=
      (z.2-(p.2+edgeSlope p q*(z.1-p.1)))*(a.d*factor p (some q))
    simp only [factor,Option.getD_some,same,↓reduceIte,at_.2.1,at_.2.2,edgeSlope]
    field_simp [sub_ne_zero.mpr (Ne.symm same)]
    ring

def weigh (dst : Reg) : Code :=
  .branch (.equal 143 5) (evaluate upright dst)
    (.branch (.equal 150 153) (evaluate collinear dst) (evaluate score dst))

theorem weigh_exec (dst : Reg) (nil_ : s.reg 5=.nil)
    (mode : s.reg 143=.nil ↔ adj=none) (args : Encoded s (basis p adj a)) :
    ∃t,(weigh dst).exec s=some t ∧ t.heap=s.heap ∧ t.reg dst=.scalar (measured p adj a) ∧
      ∀j : Reg,j.val<163 → j≠dst → t.reg j=s.reg j := by
  have fits : (weight p adj).cells≤29 := by unfold weight;split_ifs <;> decide
  obtain ⟨t,call,h,k,keep⟩ := evaluate_exec s _ fits _ args dst
  have first : s.reg 150=.scalar p.1 := args 0
  have next : s.reg 153=.scalar (adj.getD p).1 := args 3
  have vert : (Comparison.equal 143 5).target s=some (decide (adj=none)) := by
    simp [Comparison.target,nil_,mode]
  have tilt : (Comparison.equal 150 153).target s=some (decide (p.1=(adj.getD p).1)) := by
    simp [Comparison.target,first,next]
  refine ⟨t,?_,h,k,keep⟩
  simp only [weigh,Script.exec,vert,tilt,Option.bind_some]
  by_cases a : adj=none
  · simpa only [weight,a,↓reduceIte,decide_true] using call
  by_cases b : p.1=(adj.getD p).1 <;>
    simpa only [weight,a,b,↓reduceIte,decide_false,decide_true,Bool.false_eq_true] using call

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
