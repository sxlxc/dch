module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverCopy
import Mathlib.Tactic

/-! Read and release a copied key while preserving the marked editor. -/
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


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

open Merger.Physical.BridgeCode (Atom)

open Merger.Physical.BridgeCode (Script assign load)
open Parametric.Outer Kinetic.Tournament
open TicketTree.Flags (Status flags)
open Grove (original Postponed tombstones)
open JournalAdapter.InPlace.Expanded (W)
namespace Recover
variable {R T : Finset Point} {ps : List Point}
set_option maxRecDepth 6000
variable {u v z : Machine} {status : Point → Status} {w : Word}

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

def takeText : Script total 6 := instructions [.assignment (.copy (scratch 0) 3),.read 3 0 1,
    .read 3 1 2,.read 3 2 (scratch 0)]
def pop : Code := .seq 0 (takeText.code 0) (Arena.freePtr (R:=depth+26+20) (F:=4) 3)
def saved (u : Machine) (p : Point) (i : ℕ) (w : Word) : Machine :=
  (((u.put 3 (.ptr i)).put 1 (.scalar p.1)).put 2 (.scalar p.2)).put (scratch 0) w

theorem pop_runs (old : Indexed u h past a fee status n)
    (null : zeroed u) (acc : Stack frame h (cursor u) (p::ps)) :
    nullTest.target u=some false ∧
    ∃v k,pop.Runs u v 10 u.size ∧ Indexed v k past a fee status n ∧
      zeroed v ∧ Stack frame k (cursor v) ps ∧ Given v p := by
  generalize ptr : cursor u=w' at acc
  cases acc with
  | @cons k w ps i p free next =>
    obtain ⟨hit,resume⟩ := old.pop free
    refine ⟨more null ptr,?_⟩
    unfold cursor at ptr
    have ev : takeText.exec u=some (saved u p i w) := by
      simp [takeText,instructions,Script.exec,Atom.exec,Assignment.eval,saved,Store.put,ptr,hit,cell]
    let v : Machine := ⟨(saved u p i w).reg,u.heap.erase i⟩
    have safe : Safe u v :=
      ((((Safe.refl u).put 3 (by decide) (.ptr i)).put 1 (by decide) (.scalar p.1)).put
        2 (by decide) (.scalar p.2)).put (scratch 0) (by simp [scratch]) w
    have addr : (saved u p i w).reg 3=.ptr i := by simp [saved,Store.put]
    have cmd := Arena.freePtr_runs (R:=depth+26+20) (F:=4) (saved u p i w) 3 addr
      (Finmap.mem_of_lookup_eq_some hit)
    refine ⟨v,k,(Routine.seq_runs 0 (takeText.sound 0 ev).1 cmd).mono (by decide)
      (max_le le_rfl le_rfl),resume safe.held rfl,?_,?_,?_⟩
    · simpa [v,saved,zeroed,Store.put] using null
    · rw [show cursor v=w from Function.update_self ..];exact next
    · simp [Given,v,saved,Store.put]

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
