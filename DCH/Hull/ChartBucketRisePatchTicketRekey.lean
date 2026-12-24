module

public import DCH.Hull.ChartBucketRisePatchTicketFirst
public import DCH.Hull.ChartEpochTicketRekey
import Mathlib.Tactic

/-! Reuse a bottom-level directory under a larger ticket book. Each terminal obtains validity from the corresponding named key of the new book. -/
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


theorem retag_seat {w : Child}
    (update : Admission c d f h k) (seat : Seat c v fb u i)
    (same : treeNamed c.tag 0 u=treeNamed d.tag 0 w) :
    Seat d v fb w i := by
  rw [treeNamed,treeNamed,Prod.mk.injEq] at same
  obtain ⟨id_,keys⟩ := same
  obtain ⟨row,read,tip,head⟩ := seat.page
  refine ⟨by rw [←id_];exact (update.active _).mpr seat.live,?_,?_⟩
  · rw [update.page,←id_,update.head _ seat.live]
    exact ⟨row,read,tip,head⟩
  rw [update.page,←id_]
  refine ⟨?_,seat.use.closed⟩
  intro α addr slot_ x found point
  have valid := seat.use.bound addr slot_ x found point
  rw [keys] at valid
  obtain ⟨base,side,hi,off,to_,lo,up,l,r,_⟩ := valid.get
  exact ⟨valid.indexed,base,side,hi,off,to_,lo,up,l,r,Key.named_valid d.tag _,Key.named_valid d.tag _⟩

theorem retag_located
    (update : Admission c d f h k) (old : Buckets.Seek.Up.Located c v fb slot_ p' y)
    (mem : y∈PageCollectMachine.items (Buckets.Seek.Up.store d z).dir) :
    Buckets.Seek.Up.Located d v fb slot_ p' y := by
  obtain ⟨u,rfl,seat,held⟩ := old
  obtain ⟨w,same⟩ := named_data (tag:=d.tag) (p:=z.2.dir) (f:=treeNamed d.tag 0) mem
  change treeNamed c.tag 0 u=treeNamed d.tag 0 w at same
  have id_ : u.1=w.1 := congrArg (fun x : Buckets.PairPage.Named => x.1) (show
    (u.1,Key.named c.tag u.2)=(w.1,Key.named d.tag w.2) from same)
  refine ⟨w,?_,?_,?_⟩
  · exact congrArg (entry 0) same
  · rw [←id_]
    exact retag_seat update seat same
  · rw [update.page,←id_];exact held

theorem retag_rows {xs : List Cell} {ys : List Entry}
    (update : Admission c d f h k)
    (old : List.Forall₂ (Buckets.Seek.Up.Located c v fb slot_) xs ys)
    (mem : ∀e∈ys,e∈PageCollectMachine.items (Buckets.Seek.Up.store d z).dir) :
    List.Forall₂ (Buckets.Seek.Up.Located d v fb slot_) xs ys := by
  induction old with
  | nil => exact .nil
  | cons row _ ih =>
    exact .cons (retag_located update row (mem _ (List.mem_cons_self ..)))
      (ih (fun _ hi => mem _ (List.mem_cons_of_mem _ hi)))

theorem retag_table (update : Admission c d f h k)
    (same : Buckets.Seek.Up.store c z=Buckets.Seek.Up.store d z)
    (old : Table c v q fb z tab) :
    Table d v q fb z tab := by
  obtain ⟨resident,spine,head,distinct,measured,ordinary,history,live,keys,canonical,alignment⟩ := old
  rw [same] at history canonical alignment
  exact ⟨by rw [update.page];exact resident,spine,head,distinct,measured,ordinary,history,
    by rw [update.page];exact live,by rw [update.page];exact keys,canonical,
    by rw [update.page];exact retag_rows update alignment (fun _ hit => hit)⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
