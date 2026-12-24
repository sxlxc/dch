module

public import DCH.IntervalTree.Directional
public import DCH.Geometry.SupportFace
public import DCH.Incremental.Base
import Mathlib.Tactic

/-! Recover a maximal support segment from two one-sided vertical queries.
Both reported endpoints are original inputs, regardless of how many inputs
lie in the relative interior of a face. -/

@[expose] public section
noncomputable section
namespace DCH
open IntervalTree Kinetic Envelope Set Cslib.Algorithms.Lean

theorem Parametric.baseVertical_directional {h : Parametric.Base} {S n}
    (rep : Parametric.baseHeap.rep h S n) (t : ℝ) :
    DirectionalAnswer S t (Parametric.baseVertical h t).ret := by
  obtain ⟨ok,_⟩ := Incremental.seek_correct rep.2.2.2.2.1 t
  cases e : (Incremental.seek h.chain t).ret with
  | none => simpa [Parametric.baseVertical,e,DirectionalAnswer] using ok.vacant.mp e
  | some a =>
    obtain ⟨z,rfl⟩ := ok.answer _ e
    simpa [Parametric.baseVertical,e,DirectionalAnswer,Tournament.record] using
      And.intro z.stored z.rightActive

/-- The endpoints are sorted by abscissa; a singleton face repeats the
same input. All collinear ties between the endpoints are permitted. -/
structure UpperFace (S : Finset Point) (t : ℝ) (f : Face) : Prop where
  first : f.a ∈ S
  last : f.b ∈ S
  active : t ∈ activity S f.a
  tie : dual f.b t = dual f.a t
  extrema : ∀ p ∈ S, dual p t = dual f.a t → f.a.1 ≤ p.1 ∧ p.1 ≤ f.b.1

theorem UpperFace.slice {S t f} (h : UpperFace S t f) :
    convexHull ℝ (S : Set Point) ∩ {p | dual p t = dual f.a t} = segment ℝ f.a f.b :=
  upper_face_segment h.first h.last h.active h.tie h.extrema

def upperFaceQuery (forward reverse : ℝ → TimeM ℕ (Option Point)) (t : ℝ) :
    TimeM ℕ (Option Face) := do
  let l ← forward t
  let r ← reverse (-t)
  TimeM.tick 1
  return l.bind fun a => r.map fun b => ⟨a,reflectSlope b⟩

private theorem reflected_dual (p : Point) (t : ℝ) :
    dual (reflectSlope p) (-t) = dual p t := by simp [reflectSlope,dual]

theorem upperFaceQuery_correct {S : Finset Point} (forward reverse : ℝ → TimeM ℕ (Option Point))
    (fwd : ∀ t, DirectionalAnswer S t (forward t).ret)
    (rev : ∀ t, DirectionalAnswer (S.image reflectSlope) t (reverse t).ret) (t : ℝ) :
    match (upperFaceQuery forward reverse t).ret with
    | none => S = ∅
    | some f => UpperFace S t f := by
  have h := fwd t
  have k := rev (-t)
  simp only [upperFaceQuery,TimeM.ret_bind,TimeM.ret_pure]
  cases fl : (forward t).ret with
  | none => simpa [fl,DirectionalAnswer] using h
  | some l =>
    rw [fl] at h
    cases fr : (reverse (-t)).ret with
    | none =>
      rw [fr] at k
      exact Finset.image_eq_empty.mp k
    | some r =>
      rw [fr] at k
      obtain ⟨b,hb,er⟩ := Finset.mem_image.mp k.1
      subst r
      simp only [Option.bind_some,Option.map_some,reflectSlope_twice]
      have ab := (reflected_active S b t).mp k.2.1
      have tie := (ab l h.1).antisymm (h.2.1 b hb)
      refine ⟨h.1,hb,h.2.1,tie,fun p hp eq => ⟨h.2.leftmost hp eq,?_⟩⟩
      have le := k.2.leftmost (Finset.mem_image_of_mem reflectSlope hp)
        (by simpa only [reflected_dual] using eq.trans tie.symm)
      exact neg_le_neg_iff.mp le

theorem upperFaceQuery_cost (f r : ℝ → TimeM ℕ (Option Point)) (t : ℝ) :
    (upperFaceQuery f r t).time = (f t).time + (r (-t)).time + 1 := by
  simp [upperFaceQuery,Nat.add_assoc]

theorem dual_tie_turn {q a : Point} {t : ℝ} (tie : dual a t = dual q t) (z : Point) :
    turn q a z = (a.1-q.1)*(dual q t-dual z t) := by
  dsimp [dual] at tie ⊢
  unfold turn
  linear_combination (z.1-q.1)*tie

theorem dual_le_on_hull {S : Finset Point} {q : Point} {t : ℝ} (hq : t ∈ activity S q) :
    ∀ z ∈ convexHull ℝ (S : Set Point), dual q t ≤ dual z t := by
  have neg (p : Point) : dot (-t,1) p = -dual p t := by dsimp [dot,dual]; ring
  have all := dot_le_on_hull (S := (S : Set Point)) (d := (-t,1)) (c := -dual q t)
    (fun p hp => by rw [neg]; exact neg_le_neg (hq p hp))
  simpa only [neg,neg_le_neg_iff] using all

/-- Orient the supporting ray from the actual query point through either
contact endpoint. The orientation is determined by the horizontal direction
of the ray and also applies to a singleton face. -/
theorem UpperFace.contact {S t f} (h : UpperFace S t f) {q a : Point}
    (tie : dual q t = dual f.a t) (mem : a ∈ segment ℝ f.a f.b) (neq : q ≠ a) :
    Contact (convexHull ℝ (S : Set Point)) q a (decide (a.1 < q.1)) f := by
  have eq : dual a t = dual f.a t := (h.slice ▸ mem : a ∈
    convexHull ℝ (S : Set Point) ∩ {p | dual p t = dual f.a t}).2
  have ax : a.1 ≠ q.1 := by
    intro he
    apply neq
    refine Prod.ext he.symm ?_
    have same := eq.trans tie.symm
    dsimp [dual] at same
    rw [he] at same
    linarith
  have turn_eq := dual_tie_turn (eq.trans tie.symm)
  refine ⟨neq,mem,fun z hz => ?_,?_⟩
  · have bound := dual_le_on_hull h.active z hz
    rw [turn_eq,tie]
    by_cases lt : a.1 < q.1
    · simpa [lt] using mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr lt.le)
        (sub_nonpos.mpr bound)
    · simpa [lt] using mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (le_of_not_gt lt))
        (sub_nonpos.mpr bound)
  · rw [← h.slice]
    apply congrArg (fun U : Set Point => convexHull ℝ (S : Set Point) ∩ U)
    ext z
    simp only [mem_ofPred_eq,turn_eq,mul_eq_zero,sub_eq_zero,ax,false_or,tie,eq_comm]

end DCH
