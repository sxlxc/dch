module

public import DCH.Merger.Machine.ScanPivotDynamicRoutes
import Mathlib.Tactic

/-! At each finite interpretation, create both descriptor books from the exact inner call of the priority adapter. The accounts and occupied records are bounded by the volume of this same manager. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps.Books
open Symbolic
open Specialized (Setting)
open Filter
open PaperReplace.Extended (Domain)
variable {I Y : Inputs} {d : Bool} {p : Point} {L : List Point} {s : Setting}
  {v : Concrete s} {id k : ℕ} {ans : CallResult (Concrete s)}
  {w z : Bordered.State s.inner} {h h' : Inventory} {r : CallResult (Bordered.State s.inner)}
  {xs : List (Augment.Invocation s)} {a : Augment.Invocation s}
local notation "J" => I.replace d p L

def allocation := 60000+scale*endowment 125+bound

theorem volumes (v : Concrete s) :
    v.core.raw.store.size≤v.size ∧
    1+v.core.raw.inputs.left.length+v.core.raw.inputs.right.length≤v.size ∧
    (s.inner.pad v.core.raw.inputs).left.length+(s.inner.pad v.core.raw.inputs).right.length≤v.size := by
  obtain ⟨x,y⟩ := s.inner.length v.core.raw.inputs
  unfold Labelled.Manager.size Labelled.Core.size
  simp only [Bordered.ops]
  refine ⟨?_,?_,?_⟩ <;> omega

theorem allowance (own : Own v.core.raw h) : energy v.core.raw h≤allocation*v.size := by
  obtain ⟨store,small,both⟩ := volumes v
  have sum := own.ready.space.2.1.trans (Nat.mul_le_mul_left _ store)
  have funds := (own.ready.valid.funds 125).trans (Nat.mul_le_mul_left _ both)
  rw [allocation,Nat.add_mul,Nat.add_mul,Nat.mul_assoc scale]
  exact Nat.add_le_add (Nat.add_le_add sum (Nat.mul_le_mul_left _ funds))
    (Nat.mul_le_mul_left _ (by unfold concealed;omega))

theorem occupancy (own : Own v.core.raw h) :
    live v.core.raw h≤25*v.size := by
  have before := (volumes v).1
  have now := own.ready.space.1
  unfold live
  omega

open PaperReplace.Extended.Adapter

def Built (s : Setting) (I : Inputs) (ans : CallResult (Concrete s)) (h : Inventory)
    (work : ℕ) : Prop :=
  let U := (enter s.outer I).ret
  let V : Inputs := ⟨(Labelled.load s.code false U.left).ret.2,(Labelled.load s.code true U.right).ret.2⟩
  ∃raw, (Bordered.ops s.inner).create V.left V.right raw ∧
    ans=Specialized.issue s I (Labelled.issue (Labelled.buildResult s.code U raw)) ∧
    Launch s.inner V raw h work

theorem Launch.origin {f : Rim.Frame} {r : CallResult (Bordered.State f)}
    (made : Launch f I r h k) : r.state.inputs=I := by
  cases made
  rfl

def buildRate := initialRate 125*9

theorem initial_books (run : (Specialized.ops s).create I.left I.right ans) :
    ∃h k, Built s I ans h k ∧ Own ans.state.core.raw h ∧ k≤buildRate*ans.state.size+ans.time := by
  obtain ⟨_,⟨_,⟨raw,exec,rfl⟩,rfl⟩,rfl⟩ := run
  let U := (enter s.outer I).ret
  let V : Inputs := ⟨(Labelled.load s.code false U.left).ret.2,(Labelled.load s.code true U.right).ret.2⟩
  obtain ⟨h,k,launch_,own,cost⟩ := launch (I:=V) exec
  refine ⟨h,k,⟨raw,exec,rfl,launch_⟩,own,?_⟩
  let z := Specialized.issue s I (Labelled.issue (Labelled.buildResult s.code U raw))
  have small : 1+raw.state.inputs.left.length+raw.state.inputs.right.length≤z.state.size :=
    (volumes (s:=s) z.state).2.1
  rw [launch_.origin] at small
  apply (Nat.le_add_right k _).trans (cost.trans (Nat.add_le_add (Nat.mul_le_mul_left _ small) ?_))
  dsimp only [Specialized.issue,Labelled.issue,Labelled.buildResult]
  omega

end Gaps.Books

end DCH.Merger.Physical.PaperReplace.Direct.Junction
