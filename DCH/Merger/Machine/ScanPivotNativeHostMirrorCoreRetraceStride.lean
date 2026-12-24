module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceStatus
import Mathlib.Tactic

/-! The growing trial inspects a low and optionally a high boundary. The saturating predecessor is implemented by a scalar branch, including the zero and empty cases. -/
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

def pred (i l : Slot) := test 11 i (ar .sub i 12 l) (lit l 0)

theorem pred_eq (h : Units a) (val : a i=n) :
    (pred i l).act a l=↑(n-1) := by
  cases n with
  | zero => simp [pred,test,h.zero,val,lit]
  | succ n =>
    have pos : a 11<a i := by rw [h.zero,val];positivity
    simp only [pred,test,ite_eq_left pos]
    simp [ar,Arithmetic.eval,val,h.one]

theorem pred_keep (a : Bank) (i l : Slot) : Kept a ((pred i l).act a) l.val :=
  (pred i l).kept a (by simp [pred,test,ar,lit])

def nearEdge := ar .add 14 16 25 ▷ₛ pred 25 25 ▷ₛ test 15 25 (mv 15 25) noop

theorem near_edge (h : Units a) (v : Bounds a (.grow lo hi z)) :
    nearEdge.act a 25=↑(min hi (lo+z-1)) := by
  let b := (ar .add 14 16 25).act a
  have keep : Kept a b 25 := (ar .add 14 16 25).kept _ (by decide)
  have sum : b 25=↑(lo+z) := by
    change a 14+a 16=_
    rw [v.1,v.2.2,Nat.cast_add]
  let c := (pred 25 25).act b
  have low : c 25=↑(lo+z-1) := pred_eq (h.keep keep (by decide)) sum
  have high : c 15=hi := ((pred_keep b 25 25) 15 (by decide)).trans
    ((keep 15 (by decide)).trans v.2.1)
  change (test 15 25 (mv 15 25) noop).act c 25=_
  dsimp only [test]
  split
  next lt =>
    rw [high,low] at lt
    norm_cast at lt
    rw [min_eq_left lt.le]
    exact high
  next ge =>
    rw [high,low] at ge
    norm_cast at ge
    rw [min_eq_right (le_of_not_gt ge)]
    exact low

def farEdge := ar .add 25 12 24 ▷ₛ ar .add 15 12 25 ▷ₛ ar .sub 25 16 25 ▷ₛ test 25 24 (mv 24 25) noop

theorem far_edge (h : Units a) (v : Bounds a (.grow lo hi z)) (val : a 25=j) :
    farEdge.act a 24=↑(j+1) ∧ farEdge.act a 25=↑(max (j+1) (hi+1-z)) := by
  let b := (ar .add 25 12 24 ▷ₛ ar .add 15 12 25 ▷ₛ ar .sub 25 16 25).act a
  have rise : b 24=↑(j+1) := by
    change a 25+a 12=_
    rw [val,h.one,Nat.cast_add,Nat.cast_one]
  have high : b 25=↑(hi+1)-(z:ℝ) := by
    change a 15+a 12-a 16=_
    rw [v.2.1,v.2.2,h.one,Nat.cast_add,Nat.cast_one]
  change (test 25 24 (mv 24 25) noop).act b 24=_ ∧ (test 25 24 (mv 24 25) noop).act b 25=_
  dsimp only [test]
  split
  next lt =>
    rw [rise,high,sub_lt_iff_lt_add] at lt
    norm_cast at lt
    rw [max_eq_left (by omega : hi+1-z≤j+1)]
    exact ⟨rise,rise⟩
  next ge =>
    rw [rise,high,sub_lt_iff_lt_add] at ge
    norm_cast at ge
    rw [max_eq_right (by omega : j+1≤hi+1-z),Nat.cast_sub (by omega : z≤hi+1)]
    exact ⟨rise,high⟩

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
