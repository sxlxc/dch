module

public import DCH.Hull.ChartBucketRisePatchTicketDisplay
import Mathlib.Tactic

/-! The new ticket map preserves the full writable hierarchy, including masked local pages used during a split or a later revisit. -/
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

open Buckets.Seek.Up.Carry (Tier Element namedStore)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor
open NavigationBuildMachine (Bounds)
open Sentinels.Symbolic.RecordKeys (Page Item)
variable {height : ℕ} {node : Tier (height+1)} {page : ℕ→ℕ}
  {α β γ : Type} {oldTag newTag : Point→ℕ} {g₀ g₁ : α→β} {data : α→γ}
  {pg : Sentinels.Symbolic.Page α} {e₀ : Item γ}
local notation "Named" => Sentinels.Symbolic.RecordKeys.Store.named


local notation "Level_" => Rise.ChildEdit.Ancestor.Layer

theorem retag_local
    (update : Admission c d f h k)
    (off : ∀i∈tab.mask (c.page z.1),i∉c.area f → i∉d.area f)
    (same : Agrees c d 1 z)
    (old : LocalBottom c f v q fb z tab) :
    LocalBottom d f v q fb z tab := by
  obtain ⟨table,⟨w,disp⟩,root_⟩ := old
  rw [LocalBottom,images_eq update]
  exact ⟨retag_writable update off same.store table,
    ⟨w,retag_display update same disp⟩,retag_root_bound update same root_⟩

theorem retag_builtin
    (update : Admission c d f h k) (off : OutsideLayout c d f ids_ layout_)
    (same : Agrees c d (height+1) node)
    (layer : Level_ c f v q idx fb ids_ layout_ height node)
    (old : BuiltIn c f v q fb ids_ layout_ marks height node) :
    BuiltIn d f v q fb ids_ layout_ marks height node := by
  induction height with
  | zero =>
    rw [Rise.ChildEdit.Ancestor.Layer] at layer
    rw [BuiltIn,outsideZones,zoneSet,zones_eq update]
    rw [BuiltIn] at old
    exact retag_local update (off _ layer.1) same old
  | succ n ih =>
    rw [Rise.ChildEdit.Ancestor.Layer] at layer
    rw [BuiltIn] at old ⊢
    refine ⟨?_,fun e he => ih (same.children e he) (well_item layer.2.2.2 he) (old.2 e he)⟩
    rw [images_eq update,update.page]
    exact retag_view same old.1

theorem retag_standing
    (update : Admission c d f h k) (off : OutsideLayout c d f ids_ layout_)
    (same : Agrees c d (height+1) node)
    (layer : Level_ c f v q idx fb ids_ layout_ height node)
    (old : Standing c f v q fb ids_ layout_ marks height node) :
    Standing d f v q fb ids_ layout_ marks height node := by
  cases height with
  | zero =>
    rw [Rise.ChildEdit.Ancestor.Layer] at layer
    rw [Standing,outsideZones,zoneSet,zones_eq update]
    rw [Standing] at old
    exact retag_writable update (off _ layer.1) same.store old
  | succ n =>
    rw [Rise.ChildEdit.Ancestor.Layer] at layer
    rw [Standing] at old ⊢
    refine ⟨?_,fun e he => retag_builtin update off (same.children e he)
      (well_item layer.2.2.2 he) (old.2 e he)⟩
    rw [images_eq update,update.page]
    exact retag_room same old.1

theorem retag_tree
    (update : Admission c d f h k) (off : OutsideLayout c d f ids_ layout_)
    (keys : SameKeys c d idx)
    (old : StoredTree c f v q idx fb ids_ layout_ marks height node) :
    StoredTree d f v q idx fb ids_ layout_ marks height node :=
  ⟨retag_hierarchy update off keys old.ready,retag_zones update old.zones,
    retag_standing update off (named_root keys old.ready.root_) old.ready.layers old.pages,
    fun _ hi => old.active _ ((update.active _).mp hi)⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
