module

public import DCH.Hull.ChartBucketRisePatchTicketRekey
import Mathlib.Tactic

/-! A new line registration leaves the reserved routing rows and their writable read sets intact. -/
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


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity

open Buckets.Seek.Up (Table Located Entry)
open Buckets.Seek.Up.Flat.Rise.ChildEdit (Reserved Writable)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Zoning Standing StoredTree zone zoneSet outsideZones)
open Buckets.PairPage (Seat Child)
open NavigationChildren (Cell)

variable {u : Child} {p' : Cell} {y : Entry} {slot_ : ℕ→ℕ} {v : Rows 6}
  {ids_ : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ} {src_ : Rows 6}


theorem images_eq (update : Admission c d f h k) :
    images d f=images c f := by rw [images,images,update.pages]

theorem retag_reserved {p : ℕ}
    (update : Admission c d f h k)
    (off : ∀i∈tab.mask p,i∉c.area f → i∉d.area f)
    (old : Reserved c f v p tab) : Reserved d f v p tab := by
  refine ⟨old.physical,?_,?_⟩
  · intro i hi hp hd mem
    exact off i mem (fun hit => old.private_ i hit hp hd mem) hi
  · rw [images_eq update];exact old.tip

theorem retag_writable (update : Admission c d f h k)
    (off : ∀i∈tab.mask (c.page z.1),i∉c.area f → i∉d.area f)
    (same : Buckets.Seek.Up.store c z=Buckets.Seek.Up.store d z)
    (old : Writable c f v q fb z tab) :
    Writable d f v q fb z tab := by
  refine ⟨(update.active _).mpr old.active,?_,retag_table update same old.table,?_⟩
  · rw [update.page]
    exact retag_reserved update off old.reserved
  · have valid := old.align
    unfold Buckets.Seek.Up.Flat.Aligned at valid ⊢
    rw [same] at valid
    rw [update.page,images_eq update]
    exact retag_rows update valid (fun _ hit => hit)

theorem same_bottom (keys : SameKeys c d idx) (root : idx.tree.root=.live 1 z) :
    Buckets.Seek.Up.store c z=Buckets.Seek.Up.store d z := by
  have eq := keys.root
  rw [root,Root.named,Root.named,Root.live.injEq] at eq
  exact congrArg (fun v : Sentinels.Symbolic.RecordKeys.Tree 1 => v.2) (eq_of_heq eq.2)

theorem zones_eq (update : Admission c d f h k) :
    zone d layout_ marks=zone c layout_ marks := by
  funext i
  rw [zone,zone,update.page]

theorem retag_zones (update : Admission c d f h k)
    (design : Zoning c f own q ids_ layout_ marks) : Zoning d f own q ids_ layout_ marks := by
  refine ⟨fun i hi => (update.active i).mpr (design.active i hi),design.mark,?_,?_,?_,?_⟩
  · simpa only [zoneSet,zones_eq update] using design.live
  · simpa only [zone,update.page] using design.split
  · rw [images_eq update]
    simpa only [zoneSet,zones_eq update] using design.secondary
  · simpa only [zoneSet,zones_eq update] using design.payload

def OutsideLayout (c d : Config) (f : Fleet) (ids : Finset ℕ) (layout_ : ℕ→Layout) :=
  ∀u∈ids,∀i∈(layout_ u).mask (c.page u),i∉c.area f → i∉d.area f

theorem outside_layout (was : Zoning c f own q ids_ layout_ marks)
    (transfer : RetainedRows c d f own next) : OutsideLayout c d f ids_ layout_ := by
  intro u hu i hi
  apply transfer.off i
  exact was.live (Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_insert_of_mem (List.mem_toFinset.mpr hi)⟩)

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
