module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceBlock
import Mathlib.Tactic

/-! A scalar snapshot has two red and two complementary-blue cutoffs. The first or second pair is selected independently at each probe, including a probe crossing the clipping boundary. -/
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

def redL (old : Bool) : Slot := if old then 2 else 6
def redR (old : Bool) : Slot := if old then 3 else 7
def blueL (old : Bool) : Slot := if old then 4 else 8
def blueR (old : Bool) : Slot := if old then 5 else 9

def sample (a : Bank) (first : Bool) (j : ℕ) : Bool × Bool :=
  if a 1<j then (decide (¬a (redR first)<j),decide (a (blueR first)<j))
  else (decide (¬a (redL first)<j),decide (a (blueL first)<j))

def Snapshot (a : Bank) (first : Bool) (read : Bits) := ∀j,sample a first j=read j

theorem Snapshot.keep (h : Snapshot a first read) (e : Kept a b 10) : Snapshot b first read := by
  intro j
  rw [←h]
  unfold sample
  rw [e 1 (by decide),e (redR first) (by cases first <;> decide),
    e (redL first) (by cases first <;> decide),e (blueR first) (by cases first <;> decide),
    e (blueL first) (by cases first <;> decide)]

def bit (b : Bool) : ℝ := if b then 1 else 0

def compare (r u i x y : Slot) : Line :=
  test r i (lit x 0) (lit x 1) ▷ₛ test u i (lit y 1) (lit y 0)

def inspectAt (first : Bool) (i x y : Slot) : Line :=
  test 1 i (compare (redR first) (blueR first) i x y)
    (compare (redL first) (blueL first) i x y)

variable {r p q : Slot}

theorem compare_marks (a : Bank) (r l i p q : Slot) (diff : p≠q) (off : l≠p) (low : i≠p) :
    (compare r l i p q).act a p=bit (decide (¬a r<a i)) ∧
    (compare r l i p q).act a q=bit (decide (a l<a i)) := by
  by_cases h : a r<a i <;> simp [compare,chain,test,lit,h,Function.update_of_ne off,
    Function.update_of_ne low,bit] <;> split <;> simp_all

theorem inspect_marks (ok : Snapshot a first read) (val : a i=j) (diff : p≠q)
    (out : 10≤p.val) (low : i≠p) :
    (inspectAt first i p q).act a p=bit (read j).1 ∧ (inspectAt first i p q).act a q=bit (read j).2 := by
  rw [←ok j]
  have one : blueR first≠p := fun e => by
    rw [←e] at out;cases first <;> contradiction
  have two : blueL first≠p := fun e => by
    rw [←e] at out;cases first <;> contradiction
  dsimp only [inspectAt,test,sample]
  rw [←val]
  split
  · exact compare_marks a _ _ _ _ _ diff one low
  exact compare_marks a _ _ _ _ _ diff two low

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
