module

public import DCH.Hull.ChartBucketRisePatchTicketLayers
import Mathlib.Tactic

/-! Preserve the historical and numeric directories at the leaves and certify the stored endpoints under the new tag map. -/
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


open Buckets.Seek (tree)

theorem locate_addresses (update : Admission c d f h k) : Buckets.Locate.addr d=Buckets.Locate.addr c := by
  unfold Buckets.Locate.addr
  rw [update.page]

theorem physical_slots (update : Admission c d f h k) :
    physicalSlots d v=physicalSlots c v := by
  unfold physicalSlots
  rw [locate_addresses update]

theorem retag_directory {hd side_ : ℕ}
    (update : Admission c d f h k)
    (same : Agrees c d (height+1) node)
    (old : DirectoryAt c v fb height node hd side_) :
    DirectoryAt d v fb height node hd side_ := by
  have eq : tree c (height+1) node=tree d (height+1) node := same
  obtain ⟨numeric,historical,edge⟩ := old
  rw [eq] at numeric historical
  refine ⟨?_,?_,edge⟩
  · rw [update.page,locate_addresses update];exact numeric
  rw [physical_slots update,locate_addresses update]
  obtain ⟨hi,nav,desc,key,read,page_,lo,high,ptr,_⟩ := historical
  refine ⟨hi,nav,desc,key,read,?_,lo,high,ptr,?_⟩
  · exact PageSeekMachine.Stored.retag (tag:=d.tag) (p:=node.2.dir) (f:=treeNamed d.tag height) page_
  · change (∀z∈(Page.named d.tag (treeNamed d.tag height) node.2.dir).low.origin,z.Valid d.tag) ∧
      ∀z∈(Page.named d.tag (treeNamed d.tag height) node.2.dir).high.origin,z.Valid d.tag
    rw [Page.low_named,Page.high_named]
    exact ⟨Key.named_valid d.tag _,Key.named_valid d.tag _⟩

theorem retag_display {t : Tier n}
    (update : Admission c d f h k)
    (same : Agrees c d n t)
    (old : Display c f v fb n t side) : Display d f v fb n t side := by
  induction n generalizing side with
  | zero =>
    rw [Display] at old ⊢
    have eq : tree c 0 t=tree d 0 t := same
    rw [physical_slots update,←eq]
    exact ⟨old.1,retag_seat update old.2 same⟩
  | succ n ih =>
    rw [Display] at old ⊢
    obtain ⟨⟨active,head⟩,⟨p,word,dir⟩,lower⟩ := old
    refine ⟨⟨(update.active _).mpr active,?_⟩,⟨p,word,?_⟩,?_⟩
    · rw [update.page,update.head _ active];exact head
    · rw [update.page];exact retag_directory update same dir
    · intro e he
      obtain ⟨u,below⟩ := lower e he
      exact ⟨u,ih (same.children e he) below⟩

theorem retag_root_bound
    (update : Admission c d f h k)
    (same : Agrees c d (height+1) node)
    (old : ReadyRoot c v fb height node) :
    ReadyRoot d v fb height node := by
  have low := congrArg (fun s => s.dir.low) same.store
  have high := congrArg (fun s => s.dir.high) same.store
  simp only [Sentinels.Symbolic.RecordKeys.Store.named,Page.low_named,Page.high_named] at low high
  have eq : Buckets.Seek.Up.Carry.key c c.page (height+1) node=
      Buckets.Seek.Up.Carry.key d d.page (height+1) node := by
    rw [update.page]
    change (⟨c.page node.1,Key.named c.tag node.2.dir.low,Key.named c.tag node.2.dir.high⟩ : Element)=_
    rw [low,high];rfl
  rw [ReadyRoot,eq] at old
  exact bounds_valid old ⟨Key.named_valid d.tag _,Key.named_valid d.tag _⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
