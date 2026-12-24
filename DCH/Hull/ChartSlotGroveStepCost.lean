module

public import DCH.Hull.ChartSlotGroveStepEffect
import Mathlib.Tactic

/-! Separate first-use initialization from per-call work. Every opposite-side skip is charged to the sibling, and the report reserve pays the next return. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

theorem stepCost_exact (v : Layer hs ranks d p H) (skipped : List Point) :
    stepCost v skipped =
      2589+72*(UpperChain v.lines).length+357*(packet v.chosen.lines p).length+
        1147*(packet v.lines p).length+320*skipped.length := by
  have vis : v.before.visible=UpperChain v.lines := JoinDelete.inputsAt_visible ..
  unfold stepCost work cost
  rw [vis,SingletonEdit.Upper.visible,List.length_nil]
  omega

open JoinDelete.ReplyPath (credit release)

theorem Step.charged (run : Step v w s t skipped) :
    let lhs := (packet v.chosen.lines p).length
    let rhs := (packet v.lines p).length
    let bill := 8*lhs+30+1+stepCost v skipped
    bill + 2000*rhs + 320*v.chosen.lines.card + 1000*credit (v.lines.erase p) + 1200 ≤
      2000*lhs + 320*v.lines.card + 1000*credit v.lines + 72*(UpperChain v.lines).length := by
  have bound := (Layer.skipped run.receipt).2.2
  have paid := release v.hit
  dsimp only
  rw [stepCost_exact]
  unfold packet
  omega

theorem Step.receipt_bound (run : Step v w s t skipped) :
    let lhs := (packet v.chosen.lines p).length
    let rhs := (packet v.lines p).length
    let bill := 8*lhs+30+1+stepCost v skipped
    bill + 2000*rhs + 320*v.chosen.lines.card + 1200 ≤
      2000*lhs + 320*v.lines.card + 4000*(rhs+1) + 72*(UpperChain v.lines).length := by
  have bound := (Layer.skipped run.receipt).2.2
  dsimp only
  rw [stepCost_exact]
  omega

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
