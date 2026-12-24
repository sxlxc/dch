module

public import DCH.Hull.ChartBucketRisePatchTicketNames
import Mathlib.Tactic

/-! Retag all the search descriptors and interval edges of a live internal page without touching its rows. -/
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


theorem bounds_valid {addr slot : γ→ℕ} {H : Rows 4}
    (old : Bounds addr slot fb oldTag H e₀)
    (valid : (∀z∈e₀.lo.origin,z.Valid newTag) ∧ ∀z∈e₀.hi.origin,z.Valid newTag) :
    Bounds addr slot fb newTag H e₀ := by
  obtain ⟨x,u,y,r,a,b,s,l,hi,_⟩ := old.get
  exact ⟨old.indexed,x,u,y,r,a,b,s,l,hi,valid⟩

theorem retag_edges {xs : List Cell} {ys : List Element} {pg' : Sentinels.Symbolic.Page α}
    {address : α→ℕ}
    (update : Admission c d f h k)
    (old : List.Forall₂ (Edge c f v fb i tab) xs ys)
    (mem : ∀e∈ys,e∈PageCollectMachine.items (Page.named d.tag address pg')) :
    List.Forall₂ (Edge d f v fb i tab) xs ys := by
  induction old with
  | nil => exact .nil
  | @cons u e _ _ row _ ih =>
    obtain ⟨pin,⟨ref,valid⟩,x,hx,eq⟩ := row
    refine .cons ⟨pin,?_,x,(update.active _).mpr hx,eq.trans (congrFun update.page x).symm⟩
      (ih (fun _ hi => mem _ (List.mem_cons_of_mem _ hi)))
    rw [images_eq update]
    exact ⟨ref,bounds_valid valid (page_valid (mem e (List.mem_cons_self ..)))⟩

theorem retag_data {t : Tier (height+2)} {base_ : ℕ}
    (update : Admission c d f h k)
    (off : ∀i∈tab.mask (c.page t.1),i∉c.area f → i∉d.area f)
    (same : Agrees c d (height+2) t)
    (old : Data c f v q fb base_ height t tab) :
    Data d f v q fb base_ height t tab := by
  refine ⟨(update.active _).mpr old.active,?_,old.ordinary,old.history,old.length,old.distinct,?_,?_,?_,?_⟩
  · rw [update.page];exact retag_reserved update off old.stored
  · rw [update.page];exact old.source_
  · exact old.young.weaken (fun _ h => ⟨h.1,(update.active _).mpr h.2⟩)
  · intro page
    rw [←same.locations page]
    exact old.canonical page
  · intro page eq
    rw [Buckets.Seek.Up.Carry.Agree,update.page] at eq
    have rows := old.children page eq
    rw [same.locations] at rows
    rw [update.page]
    exact retag_edges (pg':=t.2.dir) (address:=Buckets.Seek.Up.Carry.location page (height+1))
      update rows (fun _ hit => hit)

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
