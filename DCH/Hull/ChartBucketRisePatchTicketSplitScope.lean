module

public import DCH.Hull.ChartBucketRisePatchTicketSplitHorizon
import Mathlib.Tactic

/-! Propagate the root size invariant forward and permission for all recorded commands backward. -/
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

open Buckets.Seek.Up
open Rise.ChildEdit.Ancestor.InPlacePort (actual_root)
local notation "LevelTwo" => Sentinels.Symbolic.Tree 2
variable {node₂ out₂ : LevelTwo} {addr : ℕ}


theorem shallow_first (flat : Shallow idx) : FirstRoot idx.tree.root := by
  cases eq : idx.tree.root with
  | empty => trivial
  | live n t =>
    have bound := flat n t eq
    have value : n=0 ∨ n=1 := by omega
    rcases value with rfl|rfl <;> trivial

theorem root_steps (ok : SizedRoot idx.tree.root) (c : Config) (xs : List Leaf) :
    SizedRoot (interim c idx xs).tree.root ∧
      (FirstRoot (interim c idx xs).tree.root → FirstRoot idx.tree.root ∧ SplitPath c idx xs) := by
  induction xs generalizing idx with
  | nil => exact ⟨ok,fun h => ⟨h,trivial⟩⟩
  | cons x xs ih =>
    obtain ⟨next,head⟩ := root_step ok c x
    obtain ⟨last,tail⟩ := ih next
    refine ⟨last,fun h => ?_⟩
    obtain ⟨before,rest⟩ := tail h
    exact ⟨(head before).1,(head before).2,rest⟩

theorem root_packet (ok : SizedRoot idx.tree.root) (a : State hs baseHeap j)
    (ids : List ℕ) (rs : List Sentinels.Symbolic.Report) :
    let last := (one a idx (.publish ids rs)).ret.data
    SizedRoot last.tree.root ∧
      (FirstRoot last.tree.root →
        FirstRoot idx.tree.root ∧ SplitPath (bookConfig a.book j) idx (Sentinels.Symbolic.endpoints rs)) := by
  dsimp only
  rw [←JournalAdapter.project (c:=bookConfig a.book j) a rfl rfl rfl,actual_root]
  exact root_steps ok _ _

theorem root_batch (ok : SizedRoot idx.tree.root) (a : State hs baseHeap j)
    (cs : List SCall) :
    let last := (batch a idx cs).ret.data
    SizedRoot last.tree.root ∧
      (FirstRoot last.tree.root → FirstRoot idx.tree.root ∧ Splittable a idx cs) := by
  induction cs generalizing idx with
  | nil => exact ⟨ok,fun h => ⟨h,trivial⟩⟩
  | cons cmd cs ih =>
    cases cmd with
    | erase i => exact ih (idx:=(one a idx (.erase i)).ret.data) ok
    | publish ids rs =>
      obtain ⟨next,head⟩ := root_packet ok a ids rs
      obtain ⟨last,tail⟩ := ih next
      refine ⟨last,fun h => ?_⟩
      obtain ⟨before,rest⟩ := tail h
      exact ⟨(head before).1,(head before).2,rest⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
