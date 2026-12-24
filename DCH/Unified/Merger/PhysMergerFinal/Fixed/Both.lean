module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Preserve
import Mathlib.Tactic

/-! Surviving rays are refreshed in order, left endpoint before right. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Fixed
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {v r q : State} {y x : SiteData} {g g' : Heap} {a : Enclosed w t}
  {pre post ys zs : List SiteData} {j : ℕ}

def Both (w : Work root I J K G u b flip p xs h f s out) (y x : SiteData) :=
  y.polarity = !b → ∃ z, Checked w y false z ∧ Checked w z true x

def EndResult (w : Work root I J K G u b flip p xs h f s out) (y : SiteData)
    (back : Bool) (x : SiteData) :=
  ((boundary y back).kind = .equality → boundary x back = boundary y back) ∧
  ∀ᶠ τ in levels, (boundary y back).kind = .established →
    ∀ i : Launch.End w τ, (boundary y back).matches τ back i →
      ∃ d : Refresh.Current w τ, (boundary x back).matches τ back d ∧ d.point = i.point

theorem Checked.result (check : Checked w y east x) (valid : Valid w y east) :
    EndResult w y east x := by
  constructor
  · intro kind
    rcases check with ⟨_,rfl⟩|⟨bad,_⟩
    · rfl
    exact (absurd (kind.symm.trans bad) (by decide))
  rcases valid with eq|⟨z,_,same,flag,nz,ok⟩
  · filter_upwards with τ
    intro bad
    exact (absurd (eq.symm.trans bad) (by decide))
  have bit : w.Decides y east flag := by
    unfold Work.Decides at ok ⊢
    unfold DisjointCoreFront.boundary at same
    rw [same]
    exact ok
  filter_upwards [bit.current nz check] with τ done
  exact fun _ => done

theorem next_of_both (src : Source a g y) (side : Seek.Matches b y)
    (pay : Launch.StampedAt a g' x) (same : Fields y x)
    (left : Checked w y false z) (right : Checked w z true x) :
    ∀ᶠ τ in levels, Refresh.Next a g' τ y x := by
  have pol := src.1.mp side
  have valid := (src.2.2 pol).2
  have low := left.result (valid false)
  have eq : boundary z true = boundary y true := left.other
  have high := right.result (by unfold Valid;rw [eq];exact valid true)
  have leftEq : boundary x false = boundary z false := right.other
  filter_upwards [low.2,high.2] with τ lo hi
  refine ⟨?_,by rw [same.1],by rw [same.1],fun _ => pay,?_,?_⟩
  · intro mem
    have bad := (src.2.1 mem).1.symm.trans pol
    cases b <;> contradiction
  · intro _ back
    cases back
    · rw [leftEq]; exact low.1
    rw [←eq]; exact high.1
  intro _ back
  cases back
  · rw [leftEq]; exact lo
  rw [←eq]; exact hi

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
