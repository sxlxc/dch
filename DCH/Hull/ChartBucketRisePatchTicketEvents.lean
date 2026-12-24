module

public import DCH.Hull.ChartBucketRisePatchTicketInsert
public import DCH.Hull.ChartBucketRisePatchPortRecords
import Mathlib.Tactic

/-! An exact, purely symbolic test for publication batches that fit. Repeated endpoints consume no spare capacity. -/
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

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}


open Rise.ChildEdit.Ancestor.InPlacePort (splitRecords accepts_iff actual_root)
open Rise (interim)
open Sentinels.Symbolic (Leaf endpoints)
variable {x : Leaf} {xs : List Leaf}

def NoSplits (a : State hs baseHeap j) (idx : Buckets.Epoch) : List SCall → Prop
  | [] => True
  | .publish ids rs :: cs =>
    splitRecords (bookConfig a.book j) idx (endpoints rs)=[] ∧
      NoSplits a (one a idx (.publish ids rs)).ret.data cs
  | .erase i :: cs => NoSplits a (one a idx (.erase i)).ret.data cs

def Clean (a : State hs baseHeap j) (idx : Buckets.Epoch) : List SCall → Prop
  | [] => True
  | .publish ids rs :: cs => Clean a (one a idx (.publish ids rs)).ret.data cs
  | .erase i :: cs =>
    (idx.db.links.canonical.owner i=none ∨ ∀u,¬(one a idx (.erase i)).ret.data.db.links.dirty u) ∧
      Clean a (one a idx (.erase i)).ret.data cs

theorem clean_publications (a : State hs baseHeap j) (idx : Buckets.Epoch)
    (pub : Publications cs) : Clean a idx cs := by
  induction cs generalizing idx with
  | nil => trivial
  | cons cmd cs ih =>
    obtain ⟨ids,rs,rfl⟩ := pub cmd List.mem_cons_self
    exact ih _ (fun _ hi => pub _ (.tail _ hi))

theorem records_eq (decode : c.point=d.point) (tag : c.tag=d.tag) (level : c.exponent=d.exponent)
    (idx : Buckets.Epoch) (xs : List Leaf) : splitRecords c idx xs=splitRecords d idx xs := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    rw [splitRecords,splitRecords,ih]
    unfold Buckets.Split.changed Buckets.Split.inserted
    rw [decode,tag,level]

theorem no_split_fits (live : idx.tree.root≠.empty)
    (issued : Registered bank a idx cs ⟨s.extra,h⟩ c f A keep)
    (none : splitRecords (bookConfig a.book j) idx (endpoints rs)=[]) :
    Accepts c idx rs := by
  obtain ⟨tag,decode,level⟩ := issued.naming
  rw [accepts_iff,records_eq (d:=bookConfig a.book j) decode tag level]
  exact ⟨fun no => (live no).elim,none⟩

theorem inserted_live (c : Config) (idx : Buckets.Epoch) (x : Leaf) :
    (Buckets.Split.inserted c idx x).tree.root≠.empty := by
  cases eq : idx.tree.root with
  | empty =>
    simp [Buckets.Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,eq]
  | live n t =>
    simp only [Buckets.Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,eq]
    split <;> simp

theorem interim_live (c : Config) (idx : Buckets.Epoch) (xs : List Leaf)
    (live : idx.tree.root≠.empty) : (interim c idx xs).tree.root≠.empty := by
  induction xs generalizing idx with
  | nil => exact live
  | cons x xs ih => exact ih _ (inserted_live c idx x)

theorem one_live (a : State hs baseHeap j) (cmd : SCall)
    (live : idx.tree.root≠.empty) :
    (one a idx cmd).ret.data.tree.root≠.empty := by
  cases cmd with
  | erase => exact live
  | publish ids rs =>
    let c := bookConfig a.book j
    rw [←JournalAdapter.project (c:=c) a rfl rfl rfl,actual_root]
    exact interim_live c idx (endpoints rs) live

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
