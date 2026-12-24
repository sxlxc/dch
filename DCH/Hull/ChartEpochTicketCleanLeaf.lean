module

public import DCH.Hull.ChartEpochTicketRanked
public import DCH.Hull.ChartEpochTicketCleanPaid
public import DCH.Hull.ChartEpochTicketStampChart
import Mathlib.Tactic

/-! The leaf operation leaves every other archive and its outstanding debt in place. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (Archived tombstones)
open Slot.Primary.Grove.Cleanup (time space Bill)
variable {past : Archived rep j}

open Slot.Primary.Grove (Postponed original)
open Slot.Primary.Grove.Cleanup (perPath)
open Owner (retireArchive)

theorem retire_marked (a : State hs baseHeap j) (p : Point) (big live)
    (low : Owner.rankZero a p live) : Retiring a p big live (StoredMarks a past)
      (StoredMarks (a.erase p big live).ret (retireArchive a past p big live)) := by
  intro im start
  refine ⟨past,start.1,?_⟩
  intro k z M next held trees
  refine ⟨trees,?_⟩
  have sub := Owner.bottom_empty a p big live low
  exact (marks_erase start.2 start.1.1 p big live _ (sub.symm ▸ Finset.empty_subset _)).kept held

theorem leaf_count (big : 256≤j) (before : Postponed a past)
    (low : Owner.rankZero a p live) :
    outstanding (a.erase p big live).ret (retireArchive a past p big live)≤outstanding a past := by
  apply Nat.le.intro
  exact outstanding_removed big before p live
    (n:=(tombstones a past (Slot.target a p live)).card)
    (r':=(a.erase p big live).ret.data.frame.epoch.head.blocks.get (Slot.target a p live))
    (by rw [Owner.bottom_empty a p big live low];exact Finset.empty_subset _)
    (by simp [Owner.bottom_empty a p big live low])

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
