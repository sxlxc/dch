module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Selected
import Mathlib.Tactic

/-! A changed exit is beyond the supporting line of the new contact.
Testing that line against the old descriptor prevents a raw transition
beyond a shortcut from spuriously lengthening the selected ray. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open DisjointCoreCreate.Anchors
variable {S V T : Finset Point} {H : Finset Shortcut}
  {τ : Params} {high : Bool} {line : Line}
  {c : PointCertificate S V H} {q : PointCertificate S T H}
  {v : SpliceView} {l r p : Point}


variable {a b : Loc}

theorem closer (same : c.origin = q.origin) (shrink : upperClosure T ⊆ upperClosure V) :
    if high then (facing c high).1 ≤ (facing q high).1
    else (facing q high).1 ≤ (facing c high).1 := by
  obtain ⟨sr,sl⟩ := q.rays.directions_congr c.rays same.symm
  obtain ⟨_,_,_,_,li,lf,ri,rf⟩ := c.rays.exits c.inside
  have mem := clippedRegion_mono shrink H (clipped q high)
  cases high
  · have eq (t : ℝ) : q.rays.rightPoint t = c.rays.rightPoint t := by
      simp [VertexRays.rightPoint,sl,same]
    change q.rays.rightPoint q.rightTime ∈ _ at mem
    rw [eq] at mem
    have le := (ri _ q.rightPos.le).mp mem
    rw [←(rf _ c.rightPos.le).mp c.rightExit] at le
    change (q.rays.rightPoint q.rightTime).1 ≤ (c.rays.rightPoint c.rightTime).1
    rw [eq]
    cases e : c.rays.toLeft <;> simp [VertexRays.rightPoint,e,le]
  have eq (t : ℝ) : q.rays.leftPoint t = c.rays.leftPoint t := by
    simp [VertexRays.leftPoint,sr,same]
  change q.rays.leftPoint q.leftTime ∈ _ at mem
  rw [eq] at mem
  have le := (li _ q.leftPos.le).mp mem
  rw [←(lf _ c.leftPos.le).mp c.leftExit] at le
  change (c.rays.leftPoint c.leftTime).1 ≤ (q.rays.leftPoint q.leftTime).1
  rw [eq]
  cases e : c.rays.toRight <;> simp [VertexRays.leftPoint,e]
  linarith

theorem beyond {A B : Point} (sw : Switch high l r A B)
    (lt : A.1 < B.1) {y : Point}
    (far : if high then p.1 ≤ y.1 else y.1 ≤ p.1)
    (ray : p.2 = edgeHeight l r p.1) (also : y.2 = edgeHeight l r y.1)
    (edge : y.2 = edgeHeight A B y.1) :
    edgeHeight A B p.1 ≤ p.2 := by
  let m := edgeSlope A B - edgeSlope l r
  have delta (x : ℝ) : edgeHeight A B x - edgeHeight l r x = m * (x - y.1) := by
    unfold m edgeHeight
    unfold edgeHeight at edge also
    linear_combination also - edge
  have gradient : (B.2 - edgeHeight l r B.1) - (A.2 - edgeHeight l r A.1) =
      m * (B.1 - A.1) := by
    have left := delta A.1
    have right := delta B.1
    rw [show edgeHeight A B A.1 = A.2 by simp [edgeHeight]] at left
    rw [show edgeHeight A B B.1 = B.2 by
      unfold edgeHeight edgeSlope
      field_simp [(sub_pos.mpr lt).ne']
      ring] at right
    linear_combination right - left
  rw [ray,←sub_nonpos,delta]
  cases high
  · have neg : m * (B.1 - A.1) < 0 := by rw [←gradient];linarith [sw.1,sw.2]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_of_mul_neg_left neg (sub_pos.mpr lt).le).le
      (sub_nonneg.mpr far)
  have pos : 0 < m * (B.1 - A.1) := by rw [←gradient];linarith [sw.1,sw.2]
  exact mul_nonpos_of_nonneg_of_nonpos (pos_of_mul_pos_left pos (sub_pos.mpr lt).le).le
    (sub_nonpos.mpr far)

def beyondBit (line : Line) (a b : Loc) : Bool :=
  line.hitA.any fun u => Shadow.side false a.point b.point line.a.point line.b.point
    u.point (line.hitB.map Loc.point)

def Accurate (τ : Params) (line : Line) (vs : List Loc) : Prop :=
  (∀ w ∈ vs, CorrectSign τ line w) ∧
    ∀ a ∈ vs, ∀ b ∈ vs, ∀ p, line.exitAt τ p →
      (line.a.eval τ).1 < (line.b.eval τ).1 → (a.eval τ).1 < (b.eval τ).1 →
      (beyondBit line a b = true ↔ edgeHeight (a.eval τ) (b.eval τ) p.1 ≤ p.2)

theorem accurate (line : Line) (vs : List Loc) : ∀ᶠ τ in levels, Accurate τ line vs := by
  apply Eventually.and
  · apply (eventually_all_finite vs.finite_toSet).mpr
    intro w _
    filter_upwards [decidePred_sound polyOrient ![line.a.point,line.b.point,w.point]] with τ hw
    simpa [CorrectSign,Loc.eval,eval_polyOrient] using hw
  apply (eventually_all_finite vs.finite_toSet).mpr
  intro a _
  apply (eventually_all_finite vs.finite_toSet).mpr
  intro b _
  cases e : line.hitA with
  | none => exact Eventually.of_forall fun _ _ hit => by simp [Line.exitAt,e] at hit
  | some u =>
    filter_upwards [side_correct false a b line u e] with τ side
    intro p hit first second
    rw [beyondBit,e,Option.any_some,side p hit first second]
    have eq : lineYAt (a.eval τ) (b.eval τ) p.1 = edgeHeight (a.eval τ) (b.eval τ) p.1 := by
      unfold lineYAt edgeHeight edgeSlope
      ring
    rw [eq]

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
