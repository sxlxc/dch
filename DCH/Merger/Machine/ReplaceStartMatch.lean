module

public import DCH.Merger.Machine.ReplaceStartFingers
public import DCH.Merger.Machine.BridgeRayCachedEdge

/-! Monotone merge of the equality list with both input chains and
the published chain. A cursor is the pointer to the first cell of the
remaining suffix. Advancing the cursor leaves its cells in place. -/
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



namespace Startup

namespace Matching
variable {I : Inputs} {xs : List Cell} {z : Tagged} {zs : List Tagged}

structure Leads where
  left : List Cell
  right : List Cell
  visible : List Cell

structure Match where
  tag : Tagged
  left : Cell × Cell
  right : Cell × Cell
  bridge : Cell × Cell

namespace Leads

def size (t : Leads) := t.left.length+t.right.length+t.visible.length

def next (t : Leads) (x : ℝ) : TimeM ℕ Leads := do
  let a ← Tips.walk true x t.left
  let b ← Tips.walk true x t.right
  let c ← Tips.walk true x t.visible
  pure ⟨a,b,c⟩

def drop (t : Leads) (x : ℝ) : Leads :=
  ⟨RayScan.frontier true x t.left,RayScan.frontier true x t.right,RayScan.frontier true x t.visible⟩

theorem move (t : Leads) (x : ℝ) :
    (t.next x).ret=t.drop x ∧ (t.next x).time+6*(t.drop x).size≤18+6*t.size := by
  have a := Tips.walk_spec true x t.left
  have b := Tips.walk_spec true x t.right
  have c := Tips.walk_spec true x t.visible
  simp only [next,drop,size,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_pure,a.1,b.1,c.1]
  exact ⟨trivial,by rw [←a.1,←b.1,←c.1]; omega⟩

theorem advance (t : Leads) {x y : ℝ} (le : x≤y) : (t.drop x).drop y=t.drop y := by
  simp only [drop,frontier_advance le]

def make (t : Leads) (z : Tagged) : Option Match := do
  let a ← nearPair true z.point.1 t.left
  let b ← nearPair true z.point.1 t.right
  let c ← nearPair true z.point.1 t.visible
  pure ⟨z,a,b,c⟩

def lookup (t : Leads) (z : Tagged) := (t.drop z.point.1).make z

/-- The three walks count every advance. The extra 43 units pay
for the event read, for checking the two columns at each cursor,
and for writing the six references, tag and link of the run cell. -/
def merge (t : Leads) : List Tagged → TimeM ℕ (List Match)
  | [] => do TimeM.tick 1; pure []
  | i::is => do
    TimeM.tick 43
    let t' ← t.next i.point.1
    let later ← t'.merge is
    pure ((t'.make i).toList ++ later)

theorem account (t : Leads) (zs : List Tagged) :
    (t.merge zs).time≤61*zs.length+6*t.size+1 := by
  induction zs generalizing t with
  | nil => change 1≤_; omega
  | cons i is ih =>
    have step := t.move i.point.1
    have rest := ih (t.drop i.point.1)
    rw [merge]
    simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons,step.1]
    omega

theorem output (t : Leads) (sorted : zs.Pairwise (fun a b => a.point.1≤b.point.1)) :
    (t.merge zs).ret=zs.filterMap t.lookup := by
  induction zs generalizing t with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨all_,tail⟩ := List.pairwise_cons.mp sorted
    have same : is.filterMap (t.drop i.point.1).lookup=is.filterMap t.lookup := by
      apply List.filterMap_congr
      intro v m
      rw [lookup,t.advance (all_ v m)]
      rfl
    rw [merge]
    simp only [TimeM.ret_bind,TimeM.ret_pure,(t.move _).1,ih _ tail,same]
    rw [List.filterMap_cons]
    unfold lookup
    cases (t.drop i.point.1).make i <;> rfl

end Leads

end Matching

end Startup

end DCH.Merger.Physical.PaperReplace
