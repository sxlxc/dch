module

public import DCH.Hull.ChartEpochTicketCleanRestore
import Mathlib.Tactic

/-! A geometric sufficient condition to resume insertion after any number of hidden deletions. -/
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


/-- R lists deletions since the last insertion. It is used by the proof only. -/
def Within (a : State hs baseHeap j) (past : Archived rep j) (R : Finset Point) :=
  ∀i∈a.data.frame.epoch.head.ranks.flatten,tombstones a past i⊆R

def Exposed (S R : Finset Point) := ∀q∈R,q∉upperClosure S

theorem from_original (a : State hs baseHeap j) : Within a (original a) ∅ := by
  intro i hi p hp
  exact ((Finset.mem_sdiff.mp hp).2 (Lifted.slot_subset a.data.frame i
    (Finset.mem_sdiff.mp hp).1)).elim

theorem Within.remove {next : Archived rep j} (prior : Within a past R) (big : 256≤j)
    (live : p∈a.data.live) (less : ∀i,(next i).lines⊆(past i).lines) :
    Within (a.erase p big live).ret next (Insert.insert p R) := by
  intro i hi q hq
  rw [(Slot.erase_order a p big live).1] at hi
  rw [tombstones,erased_live] at hq
  obtain ⟨h,off⟩ := Finset.mem_sdiff.mp hq
  by_cases he : q=p
  · exact Finset.mem_insert.mpr (.inl he)
  exact Finset.mem_insert.mpr (.inr (prior i hi
    (Finset.mem_sdiff.mpr ⟨less _ h,fun hz => off (Finset.mem_erase.mpr ⟨he,hz⟩)⟩)))

theorem Within.clear (prior : Within a past R) (archive : Postponed a past)
    (seen : Exposed a.data.live R) : outstanding a past=0 := by
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have mem := List.mem_toFinset.mp hi
  have sub : upperVertices (past i).lines⊆a.data.live := by
    intro q h
    have hq := mem_upperChain.mpr h
    rw [←archive.hull i mem] at hq
    exact Owner.member (r:=i) hq
  apply Finset.card_eq_zero.mpr
  refine Finset.eq_empty_iff_forall_notMem.mpr fun q hq => seen q (prior i mem hq) ?_
  apply upperClosure_mono sub
  rw [upperClosure_upperVertices]
  exact subset_upperClosure _ (Finset.mem_sdiff.mp hq).1

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
