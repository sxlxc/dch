module

public import DCH.Hull.ChartSlotOwnerPinSoloCycle
public import DCH.Hull.ChartEpochTicketPaired
import Mathlib.Tactic

/-! A single changed chunk uses the two existing endpoint sentinels. This fact is preserved on return. -/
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

theorem Serving.paired_publish (start : Serving a s h c f A)
    (big : 256≤j) (seen : Visible a p live) (small : Owner.Solo.Short a p live)
    (paired : PairedRoot a.data.idx)
    (found : Buckets.Renew.Available c a.data.idx
      (Writer.reports (rankBudget j) (Owner.Solo.changed a p big live))) :
    PairedRoot (a.erase p big live).ret.data.idx := by
  let b := (a.erase p big live).ret
  let ids := (Owner.Solo.prior a p live).map a.book.tag
  let reports := Writer.reports (rankBudget j) (Owner.Solo.changed a p big live)
  let mid := (one b a.data.idx (.publish ids reports)).ret.data
  have order := (erase_exact a p big live).index
  unfold Journal.publish at order
  rw [Owner.Solo.short_journal a p big live seen small] at order
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,layout,_⟩ := start.active
  have names : c.tag=b.book.tag := layout.ranks.tag
  have decode : c.point=b.book.decode := layout.ranks.names.decode
  have level := layout.ranks.names.level
  have tree : b.data.idx.tree=(Buckets.Stream.inserted c a.data.idx reports).tree := by
    have erased : b.data.idx.tree=mid.tree := by unfold b;rw [order];rfl
    rw [erased,show mid=(one b a.data.idx (.publish ids reports)).ret.data from rfl,
      ←JournalAdapter.project b decode names level,←Buckets.Stream.actual_eq,Buckets.Payload.tree]
  obtain ⟨x,rd,cache⟩ := resident_pair paired found
  change PairedRoot b.data.idx
  exact ⟨x,by rw [tree];exact rd,by rw [tree];exact cache⟩


theorem Selected.paired (start : Selected a s h c f A p live S T right)
    (big : 256≤j) (seen : Visible a p live) (small : Owner.Solo.Short a p live)
    (paired : PairedRoot a.data.idx)
    (found : Buckets.Renew.Available c a.data.idx
      (Writer.reports (rankBudget j) (Owner.Solo.changed a p big live))) :
    PairedRoot (a.erase p big live).ret.data.idx :=
  start.serving.paired_publish big seen small paired found

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
