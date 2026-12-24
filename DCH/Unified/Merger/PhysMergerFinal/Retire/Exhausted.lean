module
public import DCH.Unified.Merger.PhysMergerFinal.Retire.Program
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Budget
import Mathlib.Tactic

/-! When both ends are lost, the null result of the physical search certifies
one entire reversed piece. Its temporary cuts emit no equality handles. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Retire
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SplitterFast (fastSplitter)


open Set Contact Inward TreeSplitter

structure Reversed (S U : Finset Point) (lo hi : ℝ) : Prop where
  width : lo < hi
  strict : ∀ x ∈ Icc lo hi, roof (UpperChain U) x < roof (UpperChain S) x

variable {S T U : Finset Point} {H : Finset Shortcut} {lo hi z : ℝ}
  {f : Heap} {back : Bool} {τ : Params} {xs ys : List Loc} {s : State}

theorem exhaustion
    (out : Outcome f (!back) τ xs ys S T H (if back then hi else lo) (if back then lo else hi) z s)
    (nil : bankRegs s 6 = .nil) : z = (if back then lo else hi) ∧ Reversed S T lo hi := by
  rcases out.result with ⟨_,last,above⟩|⟨_,_,_,hit⟩
  · refine ⟨last,?_,?_⟩
    · have w := out.range.1.trans_le out.range.2
      cases back <;> simpa [axis] using w
    intro x in_
    have inside : axis (!back) x ∈
        Icc (axis (!back) (if back then hi else lo)) (axis (!back) (if back then lo else hi)) := by
      cases back <;> simp [axis,in_.1,in_.2]
    have lt := above _ inside
    rw [reflected_roof,reflected_roof] at lt
    exact lt
  have eq := nil.symm.trans hit.bank.1.1
  contradiction

theorem Reversed.clipped (rev : Reversed S T lo hi) (model : RoofSite S T U H lo hi) :
    Reversed S U lo hi := by
  refine ⟨rev.width,?_⟩
  intro x inside
  have mem : (x,roof (UpperChain U) x) ∈ upperClosure U :=
    closure_iff_roof.mpr ⟨model.span inside,le_rfl⟩
  rw [model.clipped] at mem
  exact (closure_iff_roof.mp (mem_clippedRegion.mp mem).1).2.trans_lt (rev.strict _ inside)

def piece (S T : Finset Point) (H : Finset Shortcut) (lo hi : ℝ) : SiteBand S T H :=
  .reversed (.cut lo) (.cut hi)

theorem Reversed.tiles (rev : Reversed S U lo hi) (T : Finset Point) (H : Finset Shortcut) :
    SiteBand.Tiling U lo hi [piece S T H lo hi] :=
  .cons (piece S T H lo hi)
    ⟨rev.strict _ ⟨le_rfl,rev.width.le⟩,rev.strict _ ⟨rev.width.le,le_rfl⟩,
      fun _ hx => rev.strict _ (Ioo_subset_Icc_self hx)⟩ rev.width (.nil _)

theorem no_handles : (piece S T H lo hi).handles = [] := rfl

variable {p q : Point} {read : ℝ → SiteInput S} {tree : TreeSplitter.Open ℝ}

theorem Reversed.initial (rev : Reversed S U p.1 q.1) (model : RoofSite S T U H p.1 q.1)
    (left : p.2 = roof (UpperChain S) p.1) (right : q.2 = roof (UpperChain S) q.1)
    (W : EdgeWindows S U) (back : Bool) :
    let a : InitialEnd S T U H :=
      .inverted p left ((rev.strict _ ⟨le_rfl,rev.width.le⟩).trans_eq left.symm)
    let b : InitialEnd S T U H :=
      .inverted q right ((rev.strict _ ⟨rev.width.le,le_rfl⟩).trans_eq right.symm)
    InitialRun W read a b tree [piece S T H p.1 q.1] ∧
      (if back then (scanBackward p.1 q.1 (W p.1 q.1).1.middle.reverse
        (W p.1 q.1).2.middle.reverse).hit else (scanInversion p.1 q.1
          (W p.1 q.1).1.middle (W p.1 q.1).2.middle).hit) = none := by
  intro a b
  have dom (x) (h : x ∈ Icc p.1 q.1) := And.intro (model.innerSpan x h) (model.span h)
  have no (v : Point) (m : v.1 ∈ Icc p.1 q.1) (l : v.2 = roof (UpperChain S) v.1)
      (r : v.2 = roof (UpperChain U) v.1) := (rev.strict _ m).ne (r.symm.trans l)
  cases back
  · have first := invertedScan_roofs (upperChain_increasing S) (upperChain_increasing U)
      (W p.1 q.1).1 (W p.1 q.1).2 dom
    have miss : (scanInversion p.1 q.1 (W p.1 q.1).1.middle (W p.1 q.1).2.middle).hit = none := by
      cases eq : (scanInversion p.1 q.1 (W p.1 q.1).1.middle (W p.1 q.1).2.middle).hit
      · rfl
      rw [eq] at first
      exact (no _ first.1.1 first.1.2.1 first.1.2.2).elim
    exact ⟨.allLeft _ _ rev.width miss rev.strict,miss⟩
  have last := backward_roofs (upperChain_increasing S) (upperChain_increasing U)
    (W p.1 q.1).1 (W p.1 q.1).2 dom
  have miss : (scanBackward p.1 q.1 (W p.1 q.1).1.middle.reverse
      (W p.1 q.1).2.middle.reverse).hit = none := by
    cases eq : (scanBackward p.1 q.1 (W p.1 q.1).1.middle.reverse
      (W p.1 q.1).2.middle.reverse).hit
    · rfl
    rw [eq] at last
    exact (no _ last.1.1 last.1.2.1 last.1.2.2).elim
  exact ⟨.allRight _ _ rev.width miss rev.strict,miss⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Retire
