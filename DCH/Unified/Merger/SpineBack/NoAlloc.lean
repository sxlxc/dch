module
public import DCH.Unified.Merger.SpineBack.Fixed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

namespace Fixed
open DCH.Merger.Physical.BridgeCode
open FingerTree24Mut (Step)
variable {m : ℕ}

def plain : Step m 10 → Bool
  | .alloc .. | .free .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b => plain a && plain b
  | _ => true

theorem micro {j : Fin m} {s : Step m 10} (a : plain s = true) : InPlace (s.toRoutine j) := by
  induction s with
  | alloc | free => contradiction
  | seq _ _ l r => exact seq (l (Bool.and_eq_true_iff.mp a).1) (r (Bool.and_eq_true_iff.mp a).2)
  | ifLt _ _ _ _ l r | ifEq _ _ _ _ l r =>
    exact branch (l (Bool.and_eq_true_iff.mp a).1) (r (Bool.and_eq_true_iff.mp a).2)
  | skip => intro; rfl
  | clear | const | copy | read | write =>
    intro i
    simp only [Step.toRoutine]
    split <;> rfl

theorem script (p : Script m 10) (g : Fin m) : InPlace (p.code g) := by
  induction p with
  | skip => intro; rfl
  | atom a =>
    intro i
    simp only [Script.code,Atom.code]
    split
    · cases a with
      | read | write => rfl
      | assignment a => cases a <;> rfl
    rfl
  | seq _ _ l r => exact seq l r
  | branch _ _ _ l r => exact branch l r

theorem pins : InPlace walkPins := by
  have test (b) : InPlace (Pin.test b) := seq (micro rfl) (bank (script _ _))
  have tick : InPlace Pin.tick :=
    branch (micro rfl) (seq (test true) (branch (seq (test false) (seq (micro rfl) (micro rfl))) (micro rfl)))
  have copy : InPlace (rCopy (F:=10) (16 : Fin 35) 18) := by
    intro i
    simp only [rCopy]
    split <;> rfl
  exact loop (branch copy (seq (micro rfl) (seq tick (micro rfl))))

theorem direction (j) : InPlace (dirCode j) := by
  have one (i k) : InPlace (DisjointCoreBack.poke i j k) := by
    apply branch
    · intro; rfl
    intro pc
    simp only [rWrite]
    split <;> rfl
  exact seq (one _ _) (one _ _)

end Fixed

open Fixed in
/-- Every instruction, including those inside comparison branches and
loop bodies, avoids both allocation and release. -/
theorem refreshSpine_inPlace : Fixed.InPlace refreshSpineRoutine := by
  have wipe : InPlace Wipe.loop := loop (micro rfl)
  have owner : InPlace ownerCode := loop (micro rfl)
  have cut : InPlace cutCode := loop (micro rfl)
  have splice : InPlace spliceCode := join (direction _) (direction _)
  exact join (join wipe wipe) (join (join (join splice owner) (join cut cut)) (join pins pins))

end DCH.Unified.Merger.SpineBack
