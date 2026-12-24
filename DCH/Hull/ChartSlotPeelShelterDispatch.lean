module

public import DCH.Hull.ChartSlotPeelShelterExit
import Mathlib.Tactic

/-! The two-manager delete may release any current extractor occurrence. It retains the reserved subheap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Cell Base)
open Merger.Physical.SourceSplice (setField set_keys Chain.hasPayload)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed
open JoinDelete.Physical.ExtractorGate.Routed.Site
open JoinDelete.Physical.ExtractorMove (Local)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
open scoped Classical

namespace Shelter
variable {G h k : Rows 9} {x y x' y' : Site} {D : JoinDelete.Physical.Directory}
    {l r l₀ i j : ℕ} {pre post A B ys : List Cell} {pivot : Cell}
    {F R U : Finset Point} {live : Point → Bool} {sd d : Bool}
    {src dst next z : Entry} {w u v t : Local} {ans out : Merger.CallResult Cache}
    {slots updated : Point → List ℕ} {cost peak : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "prior_" => Shelter G h x l₀ (leaf_) slots
local notation "old_" => Signalled D h x y F slots l r l₀ (leaf_) R U sd d live
local notation "mask_" => Marked D x.heap F (leafPoints (leaf_)∪R∪U) pivot.point live src next
local notation "exit_" => Exited D h x y F slots l r l₀ pre pivot post R U sd d
  src u i j w t v x' y' ans out A B dst

local notation "dispatch_" => Dispatch D h x y F slots l r l₀ pre pivot post R U sd d live src
  k x' y' updated ys z B cost peak

theorem dispatch (shelter : prior_) (old : old_) (call : dispatch_) :
    Shelter G k x' l₀ ys updated := by
  cases call with
  | hidden _ action _ =>
    exact shelter.mark old action
  | visible run =>
    have start := shelter.mark old run.mark
    have result := start.exit_held run.calls
    obtain ⟨head_,chain,_⟩ := run.calls.result
    obtain ⟨b,go,_,_,effect,_⟩ := advertise_runs head_ chain
    rw [←LocatorStack.same_end run.publish go] at effect
    exact ⟨result.shared,result.keeps.trans (Answer.lit effect chain),result.separate,result.slots_⟩
end Shelter

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
