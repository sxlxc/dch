module

public import DCH.Hull.ChartBucketRisePatchTicketEdges
import Mathlib.Tactic

/-! Transport every level of a registered hierarchy through a ticket-book extension. The mutable footprints and the physical child addresses stay unchanged. -/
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


local notation "Layered" => Rise.ChildEdit.Ancestor.Layer

theorem retag_layer
    (update : Admission c d f h k) (off : OutsideLayout c d f ids_ layout_)
    (same : Agrees c d (height+1) node)
    (old : Layered c f v q idx fb ids_ layout_ height node) :
    Layered d f v q idx fb ids_ layout_ height node := by
  induction height with
  | zero =>
    rw [Rise.ChildEdit.Ancestor.Layer] at old ⊢
    exact ⟨old.1,⟨old.2.1.extent,old.2.1.members,
      fun _ hi => old.2.1.limit _ ((update.active _).mp hi)⟩,
      retag_writable update (off _ old.1) same.store old.2.2⟩
  | succ n ih =>
    rw [Rise.ChildEdit.Ancestor.Layer] at old ⊢
    refine ⟨old.1,old.2.1,retag_data update (off _ old.1) same old.2.2.1,
      SymbolicPath.well_map old.2.2.2 ?_⟩
    intro child present hit
    exact ih (same.children _ hit) present

theorem retag_hierarchy
    (update : Admission c d f h k) (off : OutsideLayout c d f ids_ layout_)
    (keys : SameKeys c d idx)
    (old : Hierarchy c f v q idx fb height node ids_ layout_) :
    Hierarchy d f v q idx fb height node ids_ layout_ := by
  refine ⟨old.root_,?_,retag_layer update off (named_root keys old.root_) old.layers,?_,?_,?_⟩
  · rw [update.root,update.page];exact old.ptr
  · rw [update.page];exact old.distinct
  · exact fun _ hi => old.limit _ ((update.active _).mp hi)
  · rw [Public,update.pages];exact old.public_

open Patch (Pin Foot Ports)
open Buckets.Seek.Up.Carry (slot)

theorem retag_foot {H : Rows 4} {anchor : Ports} {area : Finset ℕ}
    {address : α→ℕ}
    (old : Foot id (Pin id (Buckets.Seek.Up.Carry.slot H) fb oldTag H) H
      (Page.named newTag address pg) anchor area) :
    Foot id (Pin id (Buckets.Seek.Up.Carry.slot H) fb newTag H) H
      (Page.named newTag address pg) anchor area := by
  apply old.move (fun _ _ => rfl)
  intro e he p arg pin
  obtain ⟨⟨port,desc,lo,hi,dir,lower,upper,cut,_⟩,ptr,pair⟩ := pin
  exact ⟨⟨port,desc,lo,hi,dir,lower,upper,cut,page_valid he⟩,ptr,pair⟩

theorem retag_room
    (same : Agrees c d (height+1) node)
    (old : Rise.ChildEdit.Ancestor.Room v fb c.tag i tab (namedStore c page height node)) :
    Rise.ChildEdit.Ancestor.Room v fb d.tag i tab (namedStore d page height node) := by
  rw [same.locations] at old
  obtain ⟨f,p,A,pg,size,housed,side,apart,lay⟩ := old
  exact ⟨f,p,A,pg,size,housed,side,apart,
    retag_foot (newTag:=d.tag) (address:=Buckets.Seek.Up.Carry.location page height) (pg:=node.2.dir) lay⟩

theorem retag_view
    (same : Agrees c d (height+1) node)
    (old : PageView v fb c.tag i tab (namedStore c page height node)) :
    PageView v fb d.tag i tab (namedStore d page height node) := by
  refine ⟨retag_room same old.room,?_⟩
  have held := old.directory
  rw [same.locations] at held
  rcases held.symm with numeric|held
  · exact .inr numeric
  left
  obtain ⟨f,p,A,pg,hd,size,mounted,lay⟩ := held
  exact ⟨f,p,A,pg,hd,size,mounted,
    retag_foot (newTag:=d.tag) (address:=Buckets.Seek.Up.Carry.location page height) (pg:=node.2.dir) lay⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
