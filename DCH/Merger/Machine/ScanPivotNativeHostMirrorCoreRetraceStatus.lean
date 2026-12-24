module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceProbe
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreRetraceUnpack
import Mathlib.Tactic

/-! A replay cursor records both bounds and either the doubling stride or the narrow tag. Growth clears the binary stack. On suspension, the physical continuation keeps the bounds and selects the second snapshot. -/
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

def Bounds (a : Bank) : Replay.Cursor → Prop
  | .grow lo hi z => a 14=lo ∧ a 15=hi ∧ a 16=z
  | .narrow lo hi => a 14=lo ∧ a 15=hi ∧ a 16= -1

def Flags (a : Bank) : Option (List ℕ) → Prop
  | .none => a 19=0
  | .some xs => a 19=1 ∧ ∃u,StackAt a u xs

def Active (a : Bank) (first : Bool) (cur : Replay.Cursor) (flags : Option (List ℕ)) :=
  a 17=bit (!first) ∧ Bounds a cur ∧ Flags a flags

def Current (a : Bank) (flags : Option (List ℕ)) : Mode → Prop
  | .old s => Active a true s flags
  | .new s => Active a false s flags
  | .done j => a 17=2 ∧ a 18=j

def Outcome (a : Bank) (first : Bool) (cur : Replay.Cursor) (flags : Option (List ℕ)) :
    Replay.Choice → Prop
  | .found j => a 17=2 ∧ a 18=j
  | .pause => Active a false cur flags
  | .next t => Active a first t flags

theorem Bounds.keep (h : Bounds a cur) (k : Kept a b 17) : Bounds b cur := by
  cases cur <;> simp only [Bounds,k 14 (by decide),k 15 (by decide),k 16 (by decide)] <;> exact h

theorem Flags.keep (h : Flags a flags) (e : Kept a b 22) : Flags b flags := by
  cases flags with
  | none => exact (e _ (by decide)).trans h
  | some acc =>
    obtain ⟨yes,u,high,digits⟩ := h
    exact ⟨(e _ (by decide)).trans yes,u,(e _ (by decide)).trans high,
      by rw [e 21 (by decide)];exact digits⟩

theorem Active.keep (h : Active a first cur flags) (e : Kept a b 22) : Active b first cur flags :=
  ⟨(e _ (by decide)).trans h.1,h.2.1.keep (e.lower (by decide)),h.2.2.keep e⟩

def found := lit 17 2 ▷ₛ mv 27 18
def pause := lit 17 1

theorem found_hit (h : Verdict a (.found j)) :
    Outcome (found.act a) first cur flags (.found j) := ⟨rfl,h.2⟩

theorem pause_stop (h : Bounds a cur) (e : Flags a flags) :
    Outcome (pause.act a) first cur flags .pause := by
  refine ⟨by simp [pause,lit,bit],h.keep (pause.kept a (by decide)),?_⟩
  cases flags with
  | none => exact e
  | some xs =>
    obtain ⟨yes,u,hi,digits⟩ := e
    exact ⟨yes,u,hi,digits⟩

/-- Dispatch on the four numerical tags, in order left, right, pause, hit. -/
def dispatch (left right : Line) :=
  test 26 11 left (test 12 26 found (test 11 26 pause right))

theorem dispatched {q : ProtectedSearch.Action} (units : Units a)
    (tag : Verdict a q) (left right : Line) :
    (dispatch left right).act a=(match q with
      | .found _ => found
      | .suspend => pause
      | .left => left
      | .right => right).act a := by
  cases q <;> simp only [Verdict] at tag
  · norm_num [dispatch,test,units.zero,units.one,tag.1]
  all_goals norm_num [dispatch,test,units.zero,units.one,tag]

end Retrace

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
