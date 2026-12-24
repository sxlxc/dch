module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditRemove
public import DCH.Hull.ChartBucketRisePatchTicketSplitInput
import Mathlib.Tactic

/-! The stream-side conditions no longer mention directory geometry or the final root. -/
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
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier

open Rise.Adapter.FullEdit (accountIndex)

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}

open Slot.Primary
open Grove (Archived ArchivedForest original)
open Grove.Historical (Fresh)
open Grove.Cleanup (perPath time space Bill)
variable {past target : Archived rep j} {big : 256≤j} {live : p∈a.data.live}
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
local notation "lift_runs" => JournalAdapter.InPlace.Expanded.bank_runs


open LowHistory (Request issued)
open DeferredEdits (suspended)
variable {R T : Finset Point} {xs : List Request} {del : Bool}
open Mixed.Forest.Session (Action)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
local notation "edits" => Mixed.Forest.Session.updates
variable {ops₀ : List Action}
local notation "slots_" => JournalAdapter.InPlace.Expanded.W 105

inductive CascadeStep (big : 256≤j) (n : ℕ) (a : State hs baseHeap j) (R : Finset Point) :
    Request → State hs baseHeap j → Finset Point → Prop where
  | add (p : Point) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
      (new_ : p∉R) :
      CascadeStep big n a R (false,p) (a.add p big room fresh).ret R
  | erase (p : Point) (live : p∈a.data.live) (allowed : CascadePermitted a p big live n) :
      CascadeStep big n a R (true,p) (a.erase p big live).ret
        (suspended (a.data.live.erase p) (Insert.insert p R))

inductive CascadeEnabled (big : 256≤j) (n : ℕ) : State hs baseHeap j → Finset Point → List Request → Prop where
  | nil {a : State hs baseHeap j} {R} : CascadeEnabled big n a R []
  | step {a b : State hs baseHeap j} {R T x xs} (move : CascadeStep big n a R x b T)
      (tail : CascadeEnabled big n b T xs) : CascadeEnabled big n a R (x::xs)

theorem CascadeStep.effect (go : CascadeStep big n a R (del,p) b T) :
    b.data.live=(editOp del p).apply a.data.live ∧ b.data.count=editsCount del a.data.count := by
  cases go with
  | add p room fresh =>
    have right := a.add_ok p big room fresh base_mono
    exact ⟨right.2.1,right.1⟩
  | erase p live =>
    have right := a.erase_ok p big live base_mono
    exact ⟨right.2.1,right.1⟩

theorem CascadeStep.replay_eq (step : CascadeStep big n a R (del,p) b T)
    (xs : List Request) : replay big a ((del,p)::xs)=replay big b xs := by
  cases step with
  | add p room fresh => rw [replay,dite_eq_left (And.intro room fresh)]
  | erase p live => rw [replay,dite_eq_left live]

theorem Input.cascade_enabled (ok : Input j a.data.live R a.data.count xs) :
    CascadeEnabled big (j^4) a R xs := by
  induction xs generalizing a R with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨del,p⟩ := x
    cases del with
    | false =>
      obtain ⟨fresh,room,seen,tail⟩ := ok
      have valid := a.add_ok p big room fresh base_mono
      exact .step (.add p room fresh seen) (ih (by rw [valid.2.1,valid.1];exact tail))
    | true =>
      obtain ⟨live,small,mass,tail⟩ := ok
      have valid := a.erase_ok p big live base_mono
      exact .step (.erase p live (fun _ _ =>
        ⟨fits_short a p live big small,massBound_weight a p live big mass⟩))
        (ih (by rw [valid.2.1,valid.1];exact tail))

end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
