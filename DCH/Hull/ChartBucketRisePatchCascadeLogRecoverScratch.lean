module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverBorrow
import Mathlib.Tactic

/-! Keep visible ports and the scratch area separate from both private register banks. -/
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

def zeroed (u : Machine) := u.reg (scratch 2)=.nil

def Safe (u v : Machine) :=
  ∀i : Fin total,9≤ i.val → i.val<depth ∨ depth+26≤ i.val → v.reg i=u.reg i

theorem Safe.held (safe : Safe u v) : Held u v := by
  have top (i : Fin 24) : (dict v).reg i=(dict u).reg i :=
    safe (mount i) (by simp [mount];omega) (.inr (by simp [mount]))
  refine ⟨?_,top 0,top 16,top 17⟩
  funext i
  exact safe (Fin.castAdd 24 (ChartIndex.persistent 26 i)) (by simp [ChartIndex.persistent])
    (.inl (by simp [ChartIndex.persistent,depth]))

theorem Safe.refl (u : Machine) : Safe u u := fun _ _ _ => rfl

theorem Safe.put (old : Safe u v) (d : Fin total)
    (low : d.val<9 ∨ depth≤d.val ∧ d.val<depth+26) (w : Word) :
    Safe u (v.put d w) := by
  intro i lo hi
  have ne : i≠d := by intro eq;subst i;omega
  exact (Function.update_of_ne ne ..).trans (old i lo hi)

theorem Indexed.same (old : Indexed u frame past a fee status n)
    (save : Safe u v) (heap : v.heap=u.heap) : Indexed v frame past a fee status n := by
  obtain ⟨h,eq,sep,next⟩ := old.outside
  exact next save.held (heap.trans eq) sep

def nullTest : Comparison total := .equal (scratch 0) (scratch 2)

theorem atEnd (null : zeroed u) (end_ : cursor u=.nil) : nullTest.target u=some true := by
  unfold zeroed at null
  unfold cursor at end_
  simp [nullTest,Comparison.target,end_,null]

theorem more (null : zeroed u) (ptr : cursor u=.ptr i) : nullTest.target u=some false := by
  unfold zeroed at null
  unfold cursor at ptr
  simp [nullTest,Comparison.target,ptr,null]

theorem Stable.zeroed (old : Stable u v) (zero : Recover.zeroed u) : Recover.zeroed v :=
  (old (Fin.natAdd depth 2)).trans zero

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
