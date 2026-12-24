module

public import DCH.Hull.ChartBucketRisePatchTicketSplitCost
import Mathlib.Tactic

/-! Compute permitted endpoint sequences on the symbolic index without machine images. -/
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


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
open Perturb Filter
open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier

open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (CanInsert CanPass Base)
open Buckets.Seek.Up.Flat.Rise (interim past track values stageOf)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Fits)
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort (fit_events)
open Buckets.Seek (order)
open Sentinels.Symbolic (Leaf)
open IntervalTree.BTree Maintenance
variable {x : Leaf} {xs ys : List Leaf} {r₀ : Rise.Adapter.Probe.Base}


def SplitPath (c : Config) (idx : Buckets.Epoch) : List Leaf → Prop
  | [] => True
  | x::xs => CanInsert c idx x ∧ SplitPath c (Buckets.Split.inserted c idx x) xs

theorem path_eq (r₀ : Rise.Adapter.Probe.Base) (xs ys : List Leaf) :
    CanPass r₀ xs ys ↔ SplitPath r₀.registry (r₀.atKeys xs) ys := by
  induction ys generalizing xs with
  | nil => simp [CanPass,SplitPath]
  | cons y ys ih => rw [CanPass,SplitPath,ih,Base.atKeys,Rise.snoc]

theorem path_copy (decode : c.point=d.point) (tag : c.tag=d.tag) (level : c.exponent=d.exponent)
    (idx : Buckets.Epoch) (xs : List Leaf) : SplitPath c idx xs ↔ SplitPath d idx xs := by
  induction xs generalizing idx with
  | nil => rfl
  | cons x xs ih =>
    rw [SplitPath,SplitPath,ih]
    unfold CanInsert
    rw [fit_events,fit_events]
    unfold Buckets.Split.changed Buckets.Split.inserted
    rw [decode,tag,level]

theorem path_fit (none : Rise.ChildEdit.Ancestor.InPlacePort.splitRecords c idx xs=[]) :
    SplitPath c idx xs := by
  induction xs generalizing idx with
  | nil => trivial
  | cons x xs ih =>
    simp only [Rise.ChildEdit.Ancestor.InPlacePort.splitRecords,List.append_eq_nil_iff,
      List.reverse_eq_nil_iff] at none
    exact ⟨.inl ((fit_events ..).mpr none.1),ih none.2⟩

def Splittable (a : State hs baseHeap j) (idx : Buckets.Epoch) : List SCall → Prop
  | [] => True
  | .publish ids rs::cs =>
    SplitPath (bookConfig a.book j) idx (Sentinels.Symbolic.endpoints rs) ∧
      Splittable a (one a idx (.publish ids rs)).ret.data cs
  | .erase i::cs => Splittable a (one a idx (.erase i)).ret.data cs

theorem NoSplits.splittable (none : NoSplits a idx cs) : Splittable a idx cs := by
  induction cs generalizing idx with
  | nil => trivial
  | cons cmd cs ih =>
    cases cmd with
    | erase i => exact ih none
    | publish ids rs => exact ⟨path_fit none.1,ih none.2⟩

theorem Splittable.tail (ok : Splittable a idx (cmd::cs)) :
    Splittable a (one a idx cmd).ret.data cs := by
  cases cmd with
  | erase => exact ok
  | publish => exact ok.2

theorem Clean.tail (ok : Clean a idx (cmd::cs)) :
    Clean a (one a idx cmd).ret.data cs := by
  cases cmd with
  | erase => exact ok.2
  | publish => exact ok

theorem Pending.split_accepted
    (old : Pending a idx (.publish ids rs::cs) s own rest frame c f A q fb keep)
    (ok : Splittable a idx (.publish ids rs::cs)) :
    accepts c idx ids a.book.tag rs := by
  obtain ⟨tag,pt,lv⟩ := old.registry.naming
  rw [accepts,path_eq]
  exact (path_copy (d:=bookConfig a.book j) pt tag lv idx _).mpr ok.1

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
