module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreBeamMix
import Mathlib.Tactic

/-! Endpoint-first contact on a clipped edge. If neither endpoint belongs to the ray, every contact is a strict residual sign change. This covers collinear and singleton edge cases as well. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Beam
open HullScan Set

variable {r : Probe} {e : Edge} {p q z : Point} {a b : HPoint} {u v x y c : ℝ}

def distance (r : Probe) (z : HPoint) := match r.slope with
  | none => z.y-r.origin.2*z.d
  | some _ => if r.right then z.x-r.origin.1*z.d else r.origin.1*z.d-z.x

theorem distance_at (r : Probe) (at_ : a.At p) : 0≤distance r a ↔ 0≤forward r p := by
  have eq : distance r a=forward r p*a.d := by
    cases h : r.slope <;> cases g : r.right <;>
      simp only [distance,forward,h,g,↓reduceIte,Bool.false_eq_true,at_.2.1,at_.2.2] <;> ring
  rw [eq,←zero_mul a.d,mul_le_mul_iff_left₀ at_.1,zero_mul]

def touches (r : Probe) (a : HPoint) (x : ℝ) := x=0 ∧ 0≤distance r a

theorem touches_at (at_ : a.At p) (pos : 0<c) (val : x=residual r p*(a.d*c)) :
    touches r a x ↔ r.On p := by
  rw [touches,distance_at _ at_,val,accepts]
  simp only [mul_eq_zero,(mul_pos at_.1 pos).ne',or_false]

theorem through (valid : e.Valid) (edge : e.On z) (ray : r.On z)
    (left : ¬r.On e.l) (right : ¬r.On e.r) :
    residual r e.l*residual r e.r<0 := by
  obtain ⟨u,v,hu,hv,sum,eq⟩ := segment valid edge
  have up : 0<u := lt_of_le_of_ne hu (by
    intro em
    have same : z=e.r := by simpa [blend,←em,show v=1 by linarith] using eq
    exact right (same ▸ ray))
  have vp : 0<v := lt_of_le_of_ne hv (by
    intro em
    have same : z=e.l := by simpa [blend,←em,show u=1 by linarith] using eq
    exact left (same ▸ ray))
  rw [eq,accepts,residual_affine _ _ _ sum,forward_affine _ _ _ sum] at ray
  have nz : residual r e.l≠0 := by
    intro first
    have last : residual r e.r=0 := by simpa [first,vp.ne'] using ray.1
    have l : forward r e.l<0 := lt_of_not_ge (fun h => left (accepts.mpr ⟨first,h⟩))
    have h : forward r e.r<0 := lt_of_not_ge (fun g => right (accepts.mpr ⟨last,g⟩))
    exact (add_neg (mul_neg_of_pos_of_neg up l) (mul_neg_of_pos_of_neg vp h)).not_ge ray.2
  apply neg_of_mul_neg_right _ vp.le
  rw [show v*(residual r e.l*residual r e.r)= -(u*(residual r e.l)^2) by
    linear_combination residual r e.l*ray.1]
  exact neg_neg_of_pos (mul_pos up (sq_pos_of_ne_zero nz))

def choose (r : Probe) (a b : HPoint) (x y : ℝ) : Option HPoint :=
  if touches r a x then some a else if touches r b y then some b else
  if x*y<0 then if 0≤distance r (mix a b x y) then some (mix a b x y) else none else none

def evidence (r : Probe) (e : Edge) : Option HPoint → Prop
  | none => hit r (.edge e)=none
  | some v => ∃p,v.At p ∧ e.On p ∧ r.On p

theorem Weights.choose (w : Weights r e a b x y c) (valid : e.Valid) :
    evidence r e (Beam.choose r a b x y) := by
  rw [Beam.choose]
  by_cases yes : touches r a x
  · rw [ite_eq_left yes]
    have first := (Edge.on_right valid).1.1
    exact ⟨e.l,w.left,by simp [Edge.On,edgeHeight,first],(touches_at w.left w.pos w.l).mp yes⟩
  rw [ite_eq_right yes]
  by_cases next : touches r b y
  · rw [ite_eq_left next]
    exact ⟨e.r,w.right,Edge.on_right valid,(touches_at w.right w.pos w.h).mp next⟩
  rw [ite_eq_right next]
  have l := mt (touches_at w.left w.pos w.l).mpr yes
  have h := mt (touches_at w.right w.pos w.h).mpr next
  have no (miss : ¬(x*y<0 ∧ 0≤distance r (mix a b x y))) : evidence r e none := by
    change hit r (.edge e)=none
    cases hit_ : hit r (.edge e) with
    | none => rfl
    | some p =>
      obtain ⟨on_,edge⟩ := hit_sound (f:=.edge e) valid hit_
      have cross := w.cross.mpr (through valid edge on_ l h)
      have eq := w.accurate cross valid edge (accepts.mp on_).1
      exact (miss ⟨cross,(distance_at r eq).mpr (accepts.mp on_).2⟩).elim
  split
  · rename_i neg
    split
    · rename_i pos
      obtain ⟨z,edge,same,real⟩ := w.witness neg valid
      exact ⟨z,real,edge,accepts.mpr ⟨same,(distance_at r real).mp pos⟩⟩
    exact no (fun h => by exact (by assumption : ¬0≤distance r (mix a b x y)) h.2)
  exact no (fun h => by exact (by assumption : ¬x*y<0) h.1)

end Beam

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
