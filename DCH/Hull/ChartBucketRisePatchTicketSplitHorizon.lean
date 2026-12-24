module

public import DCH.Hull.ChartBucketRisePatchTicketSplitHeight
import Mathlib.Tactic

/-! Reading a final root of height at most two with at most two children rules out any second split from an initialized index. -/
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


def SizedRoot : Sentinels.Symbolic.Root → Prop
  | .live 2 t => 2≤t.2.arity
  | _ => True

def FirstRoot : Sentinels.Symbolic.Root → Prop
  | .live 2 t => t.2.arity≤2
  | .live (_+3) _ => False
  | _ => True

def parentResult (fresh : ℕ) (k : ℕ) : BTree.Growth (Sentinels.Symbolic.Tree k) → Sentinels.Symbolic.Root
  | .one t => .live k t
  | .two l r => .live (k+1) (Sentinels.Symbolic.pair fresh l r)

theorem key_root {k : ℕ} {t : Sentinels.Symbolic.Tree k}
    (root : idx.tree.root=.live k t) (c : Config) (x : Leaf) :
    (Buckets.Split.inserted c idx x).tree.root=parentResult idx.tree.fresh k
      (Carry.growth c x idx.tree.fresh idx.tree.fresh k t).result := by
  simp only [Buckets.Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,root,
    Carry.growth,Carry.grow]
  split <;> simp_all only [parentResult]

theorem root_step (ok : SizedRoot idx.tree.root) (c : Config) (x : Leaf) :
    SizedRoot (Buckets.Split.inserted c idx x).tree.root ∧
      (FirstRoot (Buckets.Split.inserted c idx x).tree.root →
        FirstRoot idx.tree.root ∧ CanInsert c idx x) := by
  cases eq : idx.tree.root with
  | empty =>
    have fits : Fits c idx x := by intro k t h;rw [eq] at h;cases h
    exact ⟨by simp [Buckets.Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,eq,SizedRoot],
      fun _ => ⟨trivial,.inl fits⟩⟩
  | live k node =>
    rw [key_root eq]
    rw [eq] at ok
    cases k with
    | zero =>
      have fits : Fits c idx x := by intro k t h;rw [eq] at h;cases h
      refine ⟨?_,fun _ => ⟨trivial,.inl fits⟩⟩
      cases (Carry.growth c x idx.tree.fresh idx.tree.fresh 0 node).result <;> trivial
    | succ k =>
      cases k with
      | zero =>
        refine ⟨?_,fun _ => ⟨trivial,.inr ⟨node,eq⟩⟩⟩
        cases (Carry.growth c x idx.tree.fresh idx.tree.fresh 1 node).result
        · trivial
        · exact le_rfl
      | succ k =>
        cases k with
        | succ h =>
          cases (Carry.growth c x idx.tree.fresh idx.tree.fresh (h+3) node).result <;>
            exact ⟨trivial,fun no => False.elim no⟩
        | zero =>
          cases e : (Carry.growth c x idx.tree.fresh idx.tree.fresh 2 node).result with
          | two => exact ⟨trivial,fun no => False.elim no⟩
          | one t =>
            obtain ⟨up,clear⟩ := parent_growth (idx:=idx) e
            change 2≤node.2.arity at ok
            refine ⟨ok.trans up,fun bound => ⟨up.trans bound,.inl ((fit_events ..).mpr ?_)⟩⟩
            have events := clear (le_antisymm ((show t.2.arity≤2 from bound).trans ok) up)
            simp only [Buckets.Split.changed,Sentinels.Symbolic.put,eq]
            exact events

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
