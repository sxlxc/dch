module

public import DCH.Merger.Machine.ClippedCoordinates
import Mathlib.Tactic

/-! Strict intersections of a source edge with the complete line of its
endpoint owner. Squaring the determinant gives a positive homogeneous
scale for either slope order. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay
open CertificateDifference
open scoped Classical

def cutPair (e : Edge) (k : Shortcut) : EdgePair := ⟨e.l,e.r,k.left,k.right⟩

/-- Only the source edge bounds the intersection test; a shortcut names
its entire affine supporting line. -/
def acceptsCut (e : Edge) (k : Shortcut) :=
  let v := cutPair e k
  e.l.1*v.denom<v.num ∧ v.num<e.r.1*v.denom

def crossingPoint (e : Edge) (k : Shortcut) : RayScan.Homogeneous :=
  let v := cutPair e k
  ⟨v.num*denominator k,slope k*v.num+intercept k*v.denom,v.denom*denominator k⟩

theorem crossing_point {e : Edge} {k : Shortcut} {p : Point} (hit : e.cross k=some p) :
    acceptsCut e k ∧ (crossingPoint e k).At p := by
  obtain ⟨lo,hi,atE,atK,ne⟩ := Edge.cross_spec.mp hit
  let v := cutPair e k
  have left : v.a.1<v.b.1 := lo.trans hi
  have right : v.c.1<v.d.1 := k.ordered
  have nz : v.det≠0 := (v.det_ne left right).mpr ne
  have pos : 0<v.denom := mul_self_pos.mpr nz
  have line : v.top=p.1*v.det := (v.line_eq left right p.1).mp (atE.symm.trans atK)
  have col : v.num=p.1*v.denom := by rw [EdgePair.num,line,EdgePair.denom,mul_assoc]
  have test : acceptsCut e k := by
    change e.l.1*v.denom<v.num ∧ v.num<e.r.1*v.denom
    rw [col,mul_lt_mul_iff_left₀ pos,mul_lt_mul_iff_left₀ pos]
    exact ⟨lo,hi⟩
  refine ⟨test,mul_pos pos (denominator_pos k),?_,?_⟩
  · change v.num*denominator k=p.1*(v.denom*denominator k);rw [col,mul_assoc]
  · change slope k*v.num+intercept k*v.denom=_
    change slope k*v.num+intercept k*v.denom=p.2*(v.denom*denominator k)
    rw [col,atK]
    linear_combination -v.denom * height_product k p.1

theorem accepts_cut (e : Edge) (k : Shortcut) : acceptsCut e k ↔ ∃p,e.cross k=some p := by
  refine ⟨?_,fun ⟨p,hit⟩ => (crossing_point hit).1⟩
  intro ⟨lo,hi⟩
  let v := cutPair e k
  have nz : v.det≠0 := fun z => by change e.l.1*v.denom<v.num at lo;simp [EdgePair.num,EdgePair.denom,z] at lo
  have pos : 0<v.denom := mul_self_pos.mpr nz
  let x := v.num/v.denom
  have ident : x*v.denom=v.num := div_mul_cancel₀ _ pos.ne'
  have lx : e.l.1<x := (mul_lt_mul_iff_left₀ pos).mp (ident.symm ▸ lo)
  have rx : x<e.r.1 := (mul_lt_mul_iff_left₀ pos).mp (ident.symm ▸ hi)
  have left : v.a.1<v.b.1 := lx.trans rx
  have right : v.c.1<v.d.1 := k.ordered
  have top : v.top=x*v.det := mul_right_cancel₀ nz (by simpa only [EdgePair.num,EdgePair.denom,←mul_assoc] using ident.symm)
  exact ⟨(x,edgeHeight e.l e.r x),Edge.cross_spec.mpr ⟨lx,rx,rfl,(v.line_eq left right x).mpr top,(v.det_ne left right).mp nz⟩⟩

end DCH.Merger.Physical.PaperReplace.ClippedLookup
