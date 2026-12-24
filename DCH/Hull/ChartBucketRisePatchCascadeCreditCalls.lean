module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditEstimate
public import DCH.Hull.ChartBucketRisePatchTicketSplitCalls
import Mathlib.Tactic

/-! A physical session from cold memory, with a constant multiplier on the original journal bill. -/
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

open Parametric.Outer Kinetic.Tournament
open VerticalFold (SmallReply smallPort)
namespace SplitSession

variable {u v : Desk} {S : Finset Point} {w peak : ℕ}


set_option maxRecDepth 4096 in
theorem cascade_from_empty (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (start : Cold (core u) j) (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (ok : Input j ∅ ∅ 0 (edits ops₀)) :
    let a := startState hs j
    let b := replay big a (edits ops₀)
    let initial := Rise.splitFund M j a.data.idx
    let due := priceMultiple M*price hs (cascadeRate N M) M*bill j (edits ops₀)
    ∃v w fresh fee T,
      CascadeCalls j (u.size+w+pathTime j) ∅ u v w ops₀ ∧
      MarkedEditor hs j (core v) u.heap fresh b fee ∧
      DeferredEdits.Within b fresh T ∧
      b.data.live=LowHistory.result ∅ (edits ops₀) ∧ b.data.count=LowHistory.issued 0 (edits ops₀) ∧
      w+cascadeCredit N M (j^4) b fee fresh≤priceMultiple M*credit (cascadeRate N M) M a 0+(initial+due) ∧
      w≤priceMultiple M*startRate hs (cascadeRate N M) M*(4*j^4)+(initial+due) := by
  let a := startState hs j
  have old : MarkedEditor hs j (core u) u.heap (original a) a 0 := .initial start (core_heap _)
  have enabled := Input.cascade_enabled (a:=a) (big:=big) ok
  obtain ⟨v,w,b,fresh,q,T,run,ready,eq,scope,live,count,paid⟩ :=
    cascade_exact old limit compareTime (DeferredEdits.from_original _) enabled
  rw [cascadeCredit_original,weighted,Nat.zero_add,Nat.add_comm (Rise.splitFund ..),Nat.add_assoc] at paid
  have more := (cascade_total_bound hs N M j (j^4) (edits ops₀)).trans
    (Nat.mul_le_mul_left _ (total_le hs (cascadeRate N M) M (n:=j^4) le_rfl (edits ops₀)))
  rw [←Nat.mul_assoc (priceMultiple M)] at more
  have bound := paid.trans (Nat.add_le_add_left (Nat.add_le_add_left more _) _)
  subst b
  exact ⟨v,w,fresh,q,T,run,ready,scope,live,count,bound,cascade_work_bound hs big _ N M bound⟩

end SplitSession

end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
