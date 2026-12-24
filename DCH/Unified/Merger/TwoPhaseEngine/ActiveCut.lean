module
public import DCH.Unified.Merger.TwoPhaseEngine.GeneralPair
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

variable {k : Cut} {i : ℕ} {tip : Loc} {vs : List Loc}

/-- Only the intersection must survive clipping. The owned defining
caches can be strictly beyond the current face. -/
def ActiveAt (τ : Params) (T : Finset Point) (G : Finset Shortcut) (k : Cut) (d : Line) :=
  ∀ w ∈ Set.Icc (0:ℝ) 1, let z := segmentAt (k.left.eval τ) (k.right.eval τ) w
    orientReal (d.a.eval τ) (d.b.eval τ) z = 0 → z ∈ clippedRegion (upperClosure T) G

theorem cut_contact (setup : Setup x sd τ f c j back)
    (sl : CorrectSign τ j.line k.left) (sr : CorrectSign τ j.line k.right)
    (lt : (k.left.eval τ).1 < (k.right.eval τ).1)
    (mem : (⟨k.left.eval τ,k.right.eval τ,lt⟩ : Shortcut) ∈ G)
    (loc : c.origin.1 ∈ Set.Icc (k.left.eval τ).1 (k.right.eval τ).1)
    (hit : Scan.side j.line (outerTip back k) = false)
    (active : ActiveAt τ T G k j.line) :
    Scan.Contact τ (if back then c.left else c.right) k.left (some k.right) j.line := by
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
  have alt := (affine_sign (w:=0) pt pos neg).1
  have cross : (0 < F a ∧ F b ≤ 0) ∨ (F a ≤ 0 ∧ 0 < F b) := by
    rcases lt_or_ge 0 (F a) with yes|no
    · exact .inl ⟨yes,le_of_not_gt (alt.mp yes)⟩
    exact .inr ⟨no,not_not.mp (mt alt.mpr no.not_gt)⟩
  obtain ⟨w,mw,zero⟩ := straddle cross
  have on : segmentAt a b w ∈ frontier (clippedRegion (upperClosure T) G) := by
    refine ⟨subset_closure (active _ mw zero),fun inside => ?_⟩
    apply (interior_below inside mem).ne
    change (segmentAt a b w).2 = (⟨a,b,lt⟩ : Shortcut).height (segmentAt a b w).1
    simp only [segmentAt,Shortcut.height,edgeSlope]
    change a.1 < b.1 at lt
    field_simp [(sub_pos.mpr lt).ne']
    ring
  have dir := (affine_sign (w:=w) pt pos neg).2 ((aff w).symm.trans zero)
  have ahead' : ahead back c.origin (segmentAt a b w) := by
    change (segmentAt a b t).1 = c.origin.1 at col
    change a.1 < b.1 at lt
    unfold ahead
    rw [←col]
    simp only [segmentAt]
    cases back <;> simp only [Bool.false_eq_true,ite_false,ite_true] at dir ⊢ <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr dir) (sub_nonneg.mpr lt.le)]
  have eq := exit_unique setup.edge setup.origin ahead' zero on
  rw [←eq]
  refine ⟨?_,?_⟩
  · simp only [a,b,orientReal,segmentAt]
    ring
  change F a ≠ F b
  rcases cross with h|h <;> linarith


end Wing
end DCH.Unified.Merger.TwoPhaseEngine
