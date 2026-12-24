module
public import DCH.Unified.Merger.TwoPhaseEngine.CutFace
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}

variable {k : Cut} {d : Line}

theorem affine_sign {A B t w : ℝ} (pt : t ∈ Set.Icc (0:ℝ) 1)
    (pos : 0 < (1-t)*A + t*B) (neg : (if back then A else B) ≤ 0) :
    ((0 < A) ↔ ¬ 0 < B) ∧ ((1-w)*A + w*B = 0 → if back then w ≤ t else t ≤ w) := by
  have one := sub_nonneg.mpr pt.2
  have both : 0 < A ∨ 0 < B := by
    by_contra! h
    exact pos.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos one h.1)
      (mul_nonpos_of_nonneg_of_nonpos pt.1 h.2))
  cases back
  · change B ≤ 0 at neg
    have a := both.resolve_right neg.not_gt
    exact ⟨iff_of_true a neg.not_gt,fun eq => le_of_not_gt fun bad => by
      nlinarith [mul_pos (sub_pos.mpr bad) (sub_pos.mpr (neg.trans_lt a))]⟩
  change A ≤ 0 at neg
  have b := both.resolve_left neg.not_gt
  exact ⟨iff_of_false neg.not_gt (not_not.mpr b),fun eq => le_of_not_gt fun bad => by
    nlinarith [mul_pos (sub_pos.mpr bad) (sub_pos.mpr (neg.trans_lt b))]⟩

/-- If both defining points still lie on the roof, testing the far cache
is sufficient. The ray direction follows from the strict interior pivot. -/
theorem cut_bracket (setup : Setup x sd τ f c j back)
    (sl : CorrectSign τ j.line k.left) (sr : CorrectSign τ j.line k.right)
    (lt : (k.left.eval τ).1 < (k.right.eval τ).1)
    (mem : (⟨k.left.eval τ,k.right.eval τ,lt⟩ : Shortcut) ∈ G)
    (l : k.left.eval τ ∈ clippedRegion (upperClosure T) G)
    (r : k.right.eval τ ∈ clippedRegion (upperClosure T) G)
    (loc : c.origin.1 ∈ Set.Icc (k.left.eval τ).1 (k.right.eval τ).1)
    (hit : Scan.side j.line (outerTip back k) = false) :
    Scan.Bracket τ back j.line k.left (some k.right) c := by
  obtain ⟨t,pt,col,pos⟩ := above_ray mem setup.edge setup.origin loc
  let F := orientReal (j.line.a.eval τ) (j.line.b.eval τ)
  let a := k.left.eval τ
  let b := k.right.eval τ
  have aff (w : ℝ) : F (segmentAt a b w) = (1-w)*F a + w*F b := by
    simp only [F,orientReal,segmentAt]
    ring
  change 0 < F (segmentAt a b t) at pos
  rw [aff] at pos
  have neg : (if back then F a else F b) ≤ 0 := by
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
  refine ⟨segment_front mem l r mw,?_⟩
  intro zero
  have dir := (affine_sign (w:=w) pt pos neg).2 ((aff w).symm.trans zero)
  change (segmentAt a b t).1 = c.origin.1 at col
  change a.1 < b.1 at lt
  change ahead back c.origin (segmentAt a b w)
  unfold ahead
  rw [←col]
  simp only [segmentAt]
  cases back <;> simp only [Bool.false_eq_true,ite_false,ite_true] at dir ⊢ <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr dir) (sub_nonneg.mpr lt.le)]

end Wing
end DCH.Unified.Merger.TwoPhaseEngine
