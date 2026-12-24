module

public import DCH.Hull.ChartBucketRisePatchTicketSplitInsert
import Mathlib.Tactic

/-! A height-two root receiving one returned child can only grow wider. A change of width accounts for a child split. -/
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


theorem one_child_clear {u : Parent}
    (result : (Carry.growth c x idx.tree.fresh addr 1 z).result=.one u) :
    (Carry.growth c x idx.tree.fresh addr 1 z).events=[] := by
  rw [Carry.growth_succ,Carry.next] at result ⊢
  generalize eq : Carry.growth c x idx.tree.fresh z.1 0 (Carry.child c x 0 z)=b at *
  have leaf : b.events=[] := by
    rw [←eq]
    simp only [Carry.growth,Carry.grow,Sentinels.Symbolic.growWrites,Sentinels.Symbolic.initial]
    split <;> rfl
  cases page : (Carry.fixPage c x 0 z b).ret with
  | one => exact leaf
  | two => rw [page] at result;cases result

theorem parent_growth
    (result : (Carry.growth c x idx.tree.fresh addr 2 node₂).result=.one out₂) :
    node₂.2.arity≤out₂.2.arity ∧
      (out₂.2.arity=node₂.2.arity → (Carry.growth c x idx.tree.fresh addr 2 node₂).events=[]) := by
  rw [Carry.growth_succ] at result ⊢
  let b := Carry.growth c x idx.tree.fresh node₂.1 1 (Carry.child c x 1 node₂)
  change (Carry.next c x addr 1 node₂ b).result=.one out₂ at result
  cases tag : b.result with
  | one u =>
    have none := one_child_clear (idx:=idx) (z:=Carry.child c x 1 node₂) tag
    simp only [Carry.next,Carry.fixPage,tag,BTree.Growth.map,Sentinels.Symbolic.Store.repair,
      Sentinels.Symbolic.attach,BTree.Growth.one.injEq] at result
    subst out₂
    exact ⟨le_rfl,fun _ => (Rise.ChildEdit.Ancestor.InPlacePort.next_events c x addr node₂
      (fun _ => ⟨u,tag⟩)).mpr none⟩
  | two l r =>
    simp only [Carry.next,Carry.fixPage,tag,BTree.Growth.map,Sentinels.Symbolic.Store.repair] at result
    split at result
    · simp only [Sentinels.Symbolic.attach,BTree.Growth.one.injEq] at result
      subst out₂
      exact ⟨Nat.le_succ _,fun fail => False.elim ((Nat.succ_ne_self _) fail)⟩
    · cases result

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
