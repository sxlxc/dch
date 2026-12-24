module
public import DCH.Unified.Merger.TwoPhaseEngine.RaySpan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

variable {a b : Loc}

theorem incident_face (setup : Setup x sd τ f c j back)
    (edge : Adjacent (ClippedChain T G) (a.eval τ) (b.eval τ))
    (sl : CorrectSign τ j.line a) (sr : CorrectSign τ j.line b)
    (far : ahead back c.origin ((if back then a else b).eval τ))
    (hit : side j.line (if back then a else b) = false)
    (near : ahead (!back) c.origin ((if back then b else a).eval τ) ∨
      0 < orientReal (j.line.a.eval τ) (j.line.b.eval τ) ((if back then b else a).eval τ)) :
    Scan.Bracket τ back j.line a (some b) c := by
  let F := orientReal (j.line.a.eval τ) (j.line.b.eval τ)
  let A := a.eval τ
  let B := b.eval τ
  have witness : ∃ t ∈ Set.Icc (0:ℝ) 1, ahead back c.origin (segmentAt A B t) ∧
      0 < F (segmentAt A B t) := by
    by_cases col : c.origin.1 ∈ Set.Icc A.1 B.1
    · obtain ⟨t,m,e,p⟩ := face_above setup edge col
      exact ⟨t,m,by unfold ahead;rw [e];split <;> exact le_rfl,p⟩
    cases back
    · have lt : c.origin.1 < A.1 := lt_of_not_ge fun le => col ⟨le,far⟩
      exact ⟨0,by simp,by simpa [ahead,segmentAt] using lt.le,
        by simpa [F,A,segmentAt] using near.resolve_left lt.not_ge⟩
    have lt : B.1 < c.origin.1 := lt_of_not_ge fun le => col ⟨far,le⟩
    exact ⟨1,by simp,by simpa [ahead,segmentAt] using lt.le,
      by simpa [F,B,segmentAt] using near.resolve_left lt.not_ge⟩
  obtain ⟨t,pt,col,pos⟩ := witness
  have aff (w : ℝ) : F (segmentAt A B w) = (1-w)*F A + w*F B := by
    simp only [F,orientReal,segmentAt];ring
  rw [aff] at pos
  have neg : (if back then F A else F B) ≤ 0 := by
    apply le_of_not_gt
    cases back
    · exact fun h => Bool.noConfusion (hit.symm.trans ((side_iff sr).mpr h))
    exact fun h => Bool.noConfusion (hit.symm.trans ((side_iff sl).mpr h))
  refine ⟨sl,sr,?_,?_⟩
  · have h := (affine_sign (w:=0) pt pos neg).1
    intro eq
    have agree := (side_iff sl).symm.trans ((congrArg (· = true) eq).to_iff.trans (side_iff sr))
    exact iff_not_self (agree.symm.trans h)
  intro w mw
  refine ⟨face_frontier edge mw,?_⟩
  intro zero
  have dir := (affine_sign (w:=w) pt pos neg).2 ((aff w).symm.trans zero)
  have lt : A.1 < B.1 := edge.2.2.1
  change ahead back c.origin (segmentAt A B w)
  cases back <;> simp only [ahead,segmentAt,Bool.false_eq_true,ite_false,ite_true] at dir col ⊢ <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr dir) (sub_nonneg.mpr lt.le)]

end DCH.Unified.Merger.TwoPhaseEngine.Wing
