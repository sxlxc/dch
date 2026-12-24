module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceGrowth
import Mathlib.Tactic

/-! The binary prefix is applied to the current width with the exact convention of Replay.narrow. Only a genuine descent commits the tentative pop. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Retrace
open Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic ProtectedSearch Replay

variable {a b c d : Bank} {x y : ℝ} {n k m j lo hi u z : ℕ}
variable {P Q : Routine R F} {i l : Slot}

variable {first : Bool} {read prev now : Bits}

variable {cur : Replay.Cursor} {st : Mode} {flags : Option (List ℕ)} {acc : List ℕ}

def halfWidth := ar .add 29 29 25 ▷ₛ test 25 24 (mv 29 25) (pred 29 25)
def middle := pop ▷ₛ halfWidth ▷ₛ ar .add 14 25 25

theorem middle_eq (h : Units a) (st : StackAt a u (z::acc)) (val : a 24=n) (low : a 14=lo) :
    middle.act a 25=↑(lo+(if n≤2*z then z-1 else z)) := by
  have pop_ := pop.kept a (by decide : 29≤_)
  have popped_ := (popped h st).1
  let b := (ar .add 29 29 25).act (pop.act a)
  have sum : b 25=↑(2*z) := by
    change pop.act a 29+pop.act a 29=_
    rw [popped_];push_cast;ring
  have keep : Kept a b 25 := (pop_.lower (by decide)).trans
    ((ar .add 29 29 25).kept _ (by decide))
  have q : b 29=z := popped_
  have half_ : halfWidth.act (pop.act a) 25=↑(if n≤2*z then z-1 else z) := by
    change (test 25 24 (mv 29 25) (pred 29 25)).act b 25=_
    dsimp only [test]
    split
    next lt =>
      rw [sum,keep 24 (by decide),val] at lt
      norm_cast at lt
      rw [ite_eq_right (not_le_of_gt lt)]
      exact q
    next ge =>
      rw [sum,keep 24 (by decide),val] at ge
      norm_cast at ge
      rw [ite_eq_left (le_of_not_gt ge)]
      exact pred_eq (h.keep keep (by decide)) q
  have e := halfWidth.kept (pop.act a) (by decide : 25≤_)
  change halfWidth.act (pop.act a) 14+halfWidth.act (pop.act a) 25=_
  rw [e 14 (by decide),pop_ 14 (by decide),low,half_,Nat.cast_add]

def commit := pop ▷ₛ mv 29 20 ▷ₛ mv 30 21

theorem committed (h : Units a) (st : StackAt a u (z::acc)) (val : a 19=1) :
    Flags (commit.act a) (some acc) := by
  obtain ⟨x,y⟩ := popped h st
  exact ⟨(pop.kept a (by decide : 20≤_) 19 (by decide)).trans val,z,x,y⟩

theorem commit_val (a : Bank) : commit.act a 25=a 25 :=
  pop.kept a (by decide : 26≤_) 25 (by decide)

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
