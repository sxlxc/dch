module

public import DCH.Hull.ChartEpochTicketCleanPoints
public import DCH.Hull.ChartEpochTicketCleanModel
public import DCH.Hull.ChartEpochTicketTreeWidth
import Mathlib.Tactic

/-! Surviving stale points remain in exactly one physical block after a carry. -/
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

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Slot.Primary.Grove.Cleanup (perPath)
open Parametric.Outer Kinetic.Tournament
open LowHistory (Request issued)
namespace DeferredEdits
variable {past : Archived rep j} {R : Finset Point} {xs : List Request}


open Slot.Primary.Grove.Historical (Fresh)
open Slot.Primary.Grove (Postponed)
open Mixed.Forest (Fits)

/-- A proof-side overestimate of the deleted points still hidden under the live upper chain. -/
def suspended (S R : Finset Point) := R.filter fun p => p∈upperClosure S

theorem chart_projection (start : StampedChart hs j s frame past a cap fee) :
    Postponed a past := by
  cases start with
  | initial _ _ eq => rw [eq];exact .start _
  | live _ _ mark _ => exact mark.history

theorem Within.pending (inside : Within a past R) : pendingPoints a past⊆R := by
  intro p h
  obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp h
  exact inside _ (List.mem_toFinset.mp hi) mem

theorem within_of_pending (sub : pendingPoints a past⊆R) : Within a past R := by
  intro i hi q h
  exact sub (Finset.mem_biUnion.mpr ⟨i,List.mem_toFinset.mpr hi,h⟩)

theorem Within.shrink (inside : Within a past R) (archive : Postponed a past) :
    Within a past (suspended a.data.live R) :=
  within_of_pending fun _ h => Finset.mem_filter.mpr ⟨inside.pending h,pending_below archive h⟩

theorem Within.absent (inside : Within a past R) (fresh : p∉a.data.live)
    (absent : p∉R) : Fresh a past p :=
  fun i hi h => absent (inside i hi (Finset.mem_sdiff.mpr ⟨h,fresh⟩))

theorem kept_pending (mark : Stamped a s h c f A past) (new_ : Fresh a past p)
    (big room fresh_) :
    pendingPoints (a.add p big room fresh_).ret
      (Slot.Primary.Grove.Historical.after a past p big room fresh_)=pendingPoints a past := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,held,_,_,trees,_⟩ := mark.stored
  obtain ⟨_,_,ok⟩ := held.ranks.layout.ranks
  exact pending_add ok.state trees.1 new_ big room fresh_

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
