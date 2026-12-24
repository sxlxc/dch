module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetracePrepare
import Mathlib.Tactic

/-! An actual replay round combines a growing or narrow cursor step with selection of either the old or the new stored thresholds. All charges refer to Replay.one and Replay.issue on the same flags and cursor. -/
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

def stage (first : Bool) := either 16 11 (.seq 5 prepareStack (bisect first).prog) (growth first).prog

theorem staged (h : Units a) (r : Snapshot a first read) (v : Active a first cur flags)
    (side : a 1=power (k+1)+1) :
    let ans := Replay.one read (powers (k+1)) flags cur
    ∃b,RealRun (stage first) a b (20*ans.2.2) ∧ Kept a b 14 ∧ Outcome b first cur ans.2.1 ans.1 := by
  cases cur with
  | grow lo hi z =>
    have high : ¬a 16<a 11 := by rw [v.2.1.2.2,h.zero];exact not_lt_of_ge (Nat.cast_nonneg _)
    have price : (growth first).cost+1≤20*16 := by cases first <;> decide
    exact ⟨_,((growth first).runs a |>.no _ high).more price,
      (growth first).kept a (by cases first <;> decide),growing h r v⟩
  | narrow lo hi =>
    have low : a 16<a 11 := by rw [v.2.1.2.2,h.zero];norm_num
    obtain ⟨b,run,keep,cursor⟩ := initialized h v side
    have price : (bisect first).cost≤290 := by cases first <;> decide
    have out := bisected (h.keep keep (by decide)) (r.keep (keep.lower (by decide))) cursor
    have e := (bisect first).kept b (by cases first <;> decide : 14≤_)
    refine ⟨_,((run.seq ((bisect first).runs b)).yes _ low).more ?_,(keep.lower (by decide)).trans e,?_⟩
    · change _≤20*((setup k (hi-lo+1) flags).2+16)
      omega
    exact out

structure Views (a : Bank) (k : ℕ) (prev now : Bits) : Prop where
  units : Units a
  side : a 1=power (k+1)+1
  old : Snapshot a true prev
  current : Snapshot a false now

theorem Views.keep (f : Views a k prev now) (e : Kept a b 14) : Views b k prev now :=
  ⟨f.units.keep e le_rfl,(e _ (by decide)).trans f.side,
    f.old.keep (e.lower (by decide)),f.current.keep (e.lower (by decide))⟩

def round := either 12 17 noop.prog (either 17 12 (stage true) (stage false))

theorem issue_runs (input : Views a k prev now) (v : Current a flags st) :
    let ans := Replay.issue prev now (powers (k+1)) flags st
    ∃b,RealRun round a b (20*ans.2.2+2) ∧ Kept a b 14 ∧ Current b ans.2.1 ans.1 := by
  cases st with
  | done j =>
    have top : a 12<a 17 := by rw [v.1,input.units.one];norm_num
    exact ⟨_,((noop.runs a).yes _ top).more (by change 0+1≤20*0+2;decide),.refl _ _,v⟩
  | old cur =>
    have tag : a 17<a 12 := by rw [v.1,input.units.one];norm_num [bit]
    obtain ⟨b,run,keep,out⟩ := staged input.units input.old v input.side
    refine ⟨b,((run.yes _ tag).no _ (not_lt_of_ge tag.le)),keep,?_⟩
    dsimp only [Replay.issue]
    cases he : (Replay.one prev (powers (k+1)) flags cur).1 <;> rw [he] at out <;> exact out
  | new cur =>
    have tag : a 17=a 12 := by rw [v.1,input.units.one];norm_num [bit]
    obtain ⟨b,run,keep,out⟩ := staged input.units input.current v input.side
    refine ⟨b,((run.no _ (not_lt_of_ge tag.ge)).no _ (not_lt_of_ge tag.le)),keep,?_⟩
    dsimp only [Replay.issue]
    cases he : (Replay.one now (powers (k+1)) flags cur).1 <;> rw [he] at out <;> exact out

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
