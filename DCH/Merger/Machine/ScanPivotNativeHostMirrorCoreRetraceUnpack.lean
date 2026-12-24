module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceDigits
import Mathlib.Tactic

/-! An actual repeat loop consumes the powers in descending order by halving. It reproduces the complete prefix stack in Replay.unpack, then recovers the next midpoint prefix with constant work. -/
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

variable {acc : List ℕ}

def packing := repeated 13 23 push.prog

theorem packed_run (units : Units a) (st : Packing a k n u acc) :
    ∃b v,RealRun packing a b (5*(unpack (powers k) n u acc).2) ∧ Kept a b 20 ∧
      StackAt b v (unpack (powers k) n u acc).1 := by
  induction k generalizing a n u acc with
  | zero =>
    have done_ : ¬a 13<a 23 := by rw [units.half,st.weight,power];exact lt_irrefl _
    exact ⟨a,u,(ended push.prog done_).more (by change 1≤5;decide),.refl _ _,st.toStackAt⟩
  | succ k ih =>
    have active : a 13<a 23 := by rw [units.half,st.weight];exact power_full k
    have old := push.kept a (by decide : 20≤push.low)
    have next := pushes units st
    have fee : push.cost≤28 := by decide
    rw [powers,unpack]
    split <;> rename_i h
    · rw [ite_eq_left h] at next
      obtain ⟨b,v,run,same,out⟩ := ih (units.keep old (by decide)) next
      exact ⟨b,v,((push.runs a).step run active).more (by dsimp only;omega),old.trans same,out⟩
    rw [ite_eq_right h] at next
    obtain ⟨b,v,run,same,out⟩ := ih (units.keep old (by decide)) next
    exact ⟨b,v,((push.runs a).step run active).more (by dsimp only;omega),old.trans same,out⟩

/-- Tentatively pop into 29 and 30, so that a suspended search can keep its
old prefix and switch to the second color sample. -/
def pop : Line :=
  ar .add 21 21 30 ▷ₛ
  test 21 13
    (ar .mul 20 13 29)
    (ar .sub 20 12 29 ▷ₛ ar .mul 29 13 29 ▷ₛ ar .sub 30 12 30)

theorem popped (units : Units a) (st : StackAt a u (z::acc)) :
    (pop.act a) 29=z ∧ Packed z acc ((pop.act a) 30) := by
  obtain ⟨high,code⟩ := st
  generalize h : a 21=y at code
  cases code with
  | lower rest =>
    have lt : a 21<a 13 := by rw [h,units.half];linarith [rest.range.2]
    unfold pop
    dsimp only [chain,test]
    change ((if a 21<a 13 then _ else _) : Bank) _=_ ∧ Packed _ _ (((if a 21<a 13 then _ else _) : Bank) _)
    rw [ite_eq_left lt]
    change a 20*a 13=↑z ∧ Packed _ _ (a 21+a 21)
    rw [h,high,units.half]
    constructor
    · push_cast;ring
    convert rest using 1
    ring
  | upper rest =>
    have lt : ¬a 21<a 13 := by rw [h,units.half];linarith [rest.range.1]
    unfold pop
    dsimp only [chain,test]
    change ((if a 21<a 13 then _ else _) : Bank) _=_ ∧ Packed _ _ (((if a 21<a 13 then _ else _) : Bank) _)
    rw [ite_eq_right lt]
    change (a 20-a 12)*a 13=↑z ∧ Packed _ _ (a 21+a 21-a 12)
    rw [h,high,units.half,units.one]
    constructor
    · push_cast;ring
    convert rest using 1
    ring

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
