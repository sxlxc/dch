module

public import DCH.Merger.Machine.ReplaceMeter

/-! Install the endpoint fingers by four short-circuit walks.
The backward order is the existing predecessor thread. The scan stops
at the predecessor of the first point strictly beyond the other tip. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Startup


variable {h : Storage} {xs : Bool → List Cell} {root dir : ℕ}

namespace Tips

/-- Test for the end, read the next address and its coordinate, orient
and compare, then advance one link or return the current address. -/
def walk (left : Bool) (x : ℝ) : List Cell → TimeM ℕ (List Cell)
  | [] => do TimeM.tick 1; pure []
  | [a] => do TimeM.tick 3; pure [a]
  | a::b::bs => do
    TimeM.tick 6
    if x<axis left b.point then pure (a::b::bs) else walk left x (b::bs)

theorem walk_spec (left : Bool) (x : ℝ) (cs : List Cell) :
    (walk left x cs).ret=RayScan.frontier left x cs ∧ (walk left x cs).time≤6*cs.length+1 ∧
    (walk left x cs).time+6*(walk left x cs).ret.length≤6*cs.length+6 := by
  induction cs with
  | nil => exact ⟨rfl,le_rfl,by change 1≤6; decide⟩
  | cons a tail ih =>
    cases tail with
    | nil => exact ⟨rfl,by change 3≤7; decide,by change 9≤12; decide⟩
    | cons b bs =>
      rw [walk,RayScan.frontier]
      split
      · simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,TimeM.ret_bind,TimeM.ret_pure,
          List.length_cons]
        exact ⟨trivial,by constructor <;> omega⟩
      · simp only [TimeM.time_bind,TimeM.time_tick,TimeM.ret_bind,List.length_cons] at ih ⊢
        exact ⟨ih.1,by constructor <;> omega⟩

/-- The headers provide either extremum of a source in one read. -/
def seek (xs : Bool → List Cell) (i : Ray) : TimeM ℕ Word := do
  TimeM.tick 6
  match tipOf (xs (!i.1)) i.2 with
  | none => pure .nil
  | some c =>
    let ans ← walk i.2 (axis i.2 c.point) (oriented i.2 (xs i.1))
    pure (word ans.head?)

theorem seek_spec (xs : Bool → List Cell) (i : Ray) :
    (seek xs i).ret=rayWord xs i ∧ (seek xs i).time≤6*(xs i.1).length+7 := by
  simp only [seek,rayWord,slotWord,atRay,atTip,TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick]
  cases tipOf (xs (!i.1)) i.2 with
  | none => exact ⟨rfl,by simp [TimeM.time_pure]⟩
  | some c =>
    have spec := walk_spec i.2 (axis i.2 c.point) (oriented i.2 (xs i.1))
    have len : (oriented i.2 (xs i.1)).length=(xs i.1).length := by unfold oriented; split <;> simp
    rw [len] at spec
    simp only [TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_pure,spec.1]
    exact ⟨rfl,by omega⟩

def seed (dir : ℕ) (xs : Bool → List Cell) : List Ray → Storage → TimeM ℕ Storage
  | [],h => pure h
  | i::is,h => do
    let slot ← seek xs i
    TimeM.tick 1
    seed dir xs is (setField h dir (rayField i) slot)

theorem seed_spec (dir : ℕ) (xs : Bool → List Cell) (is : List Ray) (h : Storage) :
    (seed dir xs is h).ret=repaint dir xs is h ∧
    (seed dir xs is h).time≤(is.map fun i => 6*(xs i.1).length+8).sum := by
  induction is generalizing h with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i is ih =>
    have step := seek_spec xs i
    have rest := ih (setField h dir (rayField i) (rayWord xs i))
    rw [seed,repaint]
    simp only [TimeM.ret_bind,TimeM.time_bind,TimeM.time_tick,List.map_cons,List.sum_cons,step.1]
    exact ⟨rest.1,by omega⟩

end Tips

end Startup

end DCH.Merger.Physical.PaperReplace
