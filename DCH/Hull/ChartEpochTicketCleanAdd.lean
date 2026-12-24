module

public import DCH.Hull.ChartEpochTicketCleanCarry
public import DCH.Hull.ChartEpochTicketStampExpand
public import DCH.Hull.ChartEpochTicketTreeSpace
import Mathlib.Tactic

/-! Insertion carries the same credit for earlier hidden deletions, including across promotions. -/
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


open Mixed.Forest (Fits unitPrice)

theorem insert_paid (rates : Rates) (big : 256≤j)
    (old : StampedChart hs j s frame past a cap fee)
    (inside : Within a past R) (p : Point)
    (fresh : p∉a.data.live) (room : a.data.count+1≤2^(j+1))
    (few : Fits j (a.data.live.card+1) (a.data.count+1)) (absent : p∉R) :
    let b := (a.add p big room fresh).ret
    ∃t m w q future,stampAdd.Runs (nextRequest s p) t w (s.size+w) ∧
      StampedChart hs j t frame future b m q ∧ Within b future R ∧
      w+rates.cleanCredit b q (2*rankBudget j) future≤
        rates.cleanCredit a fee (2*rankBudget j) past+unitPrice rates hs j := by
  have limit : rates.insertBudget hs*(j+1)≤unitPrice rates hs j :=
    (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have short := few.short big a p room fresh
  have new_ := inside.absent fresh absent
  by_cases cold : outstanding a past=0
  · obtain ⟨t,m,w,q,run,next,_,paid⟩ := ((old.restore cold).argument p).expand_queue
      rates p big room fresh (next_argument s p) short
    refine ⟨t,m,w,q,_,run.peak_by_time,next,?_,?_⟩
    · exact fun i hi => (from_original _ i hi).trans (Finset.empty_subset _)
    simp only [Rates.cleanCredit,outstanding_original,cold,Nat.zero_mul,Nat.add_zero]
    omega
  have mark : ∃h c f A,Stamped a s h c f A past := by
    cases old with
    | initial _ _ eq => exact (cold (by rw [eq,outstanding_original])).elim
    | live _ _ active _ => exact ⟨_,_,_,_,active⟩
  obtain ⟨h,c,f,A,mark⟩ := mark
  obtain ⟨t,m,w,q,run,next,_,paid⟩ := (old.argument p).expand_archived
    rates p big room fresh (next_argument s p) short new_
  have eq := kept_pending mark new_ big room fresh
  refine ⟨t,m,w,q,_,run.peak_by_time,next,within_of_pending (eq.symm ▸ inside.pending),?_⟩
  dsimp only [Rates.cleanCredit]
  rw [←pending_count (chart_projection next),eq,pending_count mark.history]
  omega

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
