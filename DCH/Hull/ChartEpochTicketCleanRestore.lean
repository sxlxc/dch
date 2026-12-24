module

public import DCH.Hull.ChartEpochTicketCleanErase
import Mathlib.Tactic

/-! An empty pending list restores the ordinary block representation on the same heap. -/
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

open Slot.Primary.Grove (original Family Postponed)
open Slot.Primary.Grove.Cleanup (perPath)

theorem outstanding_original (a : State hs baseHeap j) : outstanding a (original a)=0 := by
  refine Finset.sum_eq_zero (fun i _ => ?_)
  exact Finset.card_eq_zero.mpr (Finset.sdiff_eq_empty_iff_subset.mpr (Lifted.slot_subset a.data.frame i))

theorem family_transfer {ranks : Finset ℕ} {dir : JoinDelete.Physical.Directory}
    {heap : Rows 9} {b d : Outer.Block rep} {u : ℕ} {xs : List Merger.Physical.Cell}
    (prior : Family hs ranks ∅ dir heap b u xs) (lines : d.lines=b.lines) (weight : d.weight=b.weight) :
    Family hs ranks ∅ dir heap d u xs := by
  cases prior with
  | tip old mem space =>
    refine .tip (lines.symm ▸ old) ⟨weight.trans mem.unit,?_,mem.bottom,mem.away,
      mem.detached,mem.controller,mem.reserve⟩ space
    rw [lines];exact mem.small
  | branch eq size bal fork left right dis live idx =>
    exact .branch (lines.trans eq) (weight.trans size) bal fork left right dis live idx

theorem Stamped.restore (old : Stamped a s h c f A past) (zero : outstanding a past=0) :
    Stamped a s h c f A (original a) := by
  obtain ⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,started,held,protect,fleet,archive,flags⟩ :=
    old.stored
  obtain ⟨_,_,ok⟩ := held.ranks.layout.ranks
  have same (i) (hi : i∈a.data.frame.epoch.head.ranks.flatten) : (original a i).lines=(past i).lines := by
    have no : (tombstones a past i).card=0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp zero _ (List.mem_toFinset.mpr hi)
    exact (archive.1.live _ hi).trans (Finset.inter_eq_left.mpr
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp no)))
  refine ⟨⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,started,held,protect,fleet,
    ⟨.start a,?_⟩,?_⟩,old.root,old.index⟩
  · intro i hi
    obtain ⟨_,u,xs,ptr,tree⟩ := archive.2 i hi
    exact ⟨(ok.roots _ hi).1,u,xs,ptr,family_transfer tree (same _ hi) (archive.1.mass _ hi)⟩
  · intro i hi q hq
    rw [same i hi] at hq
    exact flags i hi q hq

theorem StampedChart.restore (old : StampedChart hs j s frame past a cap fee)
    (zero : outstanding a past=0) : StampedChart hs j s frame (original a) a cap fee := by
  cases old with
  | initial cold eq _ => exact .initial cold eq rfl
  | live eq dis prior pair => exact .live eq dis (prior.restore zero) pair

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
