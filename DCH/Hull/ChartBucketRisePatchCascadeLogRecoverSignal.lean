module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverReplay
import Mathlib.Tactic

/-! Route the log cursor into its own register, preserving the table and both status flags. -/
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
open Restoration (revive_one clear_one suspend_one)
variable {u v z : Machine} {status : Point → Status} {w : Word}

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

variable {t : WideStore 105}

def protect (u : Machine) := Store.extra (R:=depth+1) (K:=49) u
def result (u : Machine) (t : WideStore 105) (w : Word) : Machine :=
  (recordState t w).extend (protect u)

theorem extract (u : Machine) :
    recordState (work u) (cursor u)=Store.base (R:=depth+1) (K:=49) u := by
  have eq : (fun _ : Fin 1 => cursor u)=Store.extra (R:=depth) (K:=1)
      (Store.base (R:=depth+1) (K:=49) u) := by
    funext i;fin_cases i;rfl
  unfold recordState
  rw [eq,as_base]
  exact Store.extend_base (R:=depth) (K:=1) _

theorem result_runs {time peak : ℕ} {op : Routine (depth+1) 6}
    (go : op.Runs (recordState (work u) (cursor u)) (recordState t w) time peak) :
    (op.bank 49).Runs u (result u t w) time peak := by
  have run := op.bank_runs (protect u) go
  rw [extract] at run
  unfold protect at run
  rw [Store.extend_base] at run
  exact run

theorem result_cursor (t : WideStore 105) (w : Word) (u : Machine) :
    cursor (result u t w)=w := by
  change ((recordState t w).extend (protect u)).reg
    (Fin.castAdd 49 (Fin.natAdd depth (0 : Fin 1)))=w
  simp [recordState,Store.extend]

theorem result_work (t : WideStore 105) (w : Word) (u : Machine) :
    work (result u t w)=t := by
  rw [as_base]
  change Store.base (R:=depth) (K:=1)
    (Store.base (R:=depth+1) (K:=49) ((recordState t w).extend (protect u)))=t
  rw [Store.base_extend,recordState,Store.base_extend]

theorem result_word (t : WideStore 105) (w : Word) (u : Machine) (i : Fin 49) :
    (result u t w).reg (Fin.natAdd (depth+1) i)=u.reg (Fin.natAdd (depth+1) i) := by
  simp [result,Store.extend,protect,Store.extra]

theorem result_index (start : TicketTree.Flags.Ready h (dict u) status n p)
    (sep : h.Disjoint frame) (after : Chart hs j t (h ∪ frame) past a fee) (w : Word) :
    Indexed (result u t w) frame past a fee status n (some p) := by
  have keep : TicketTree.Flags.Keeps (dict u) (dict (result u t w)) :=
    ⟨result_word t w u 25,result_word t w u 41,result_word t w u 42⟩
  refine ⟨h,sep,?_,start.transfer keep (result_word t w u 43)⟩
  rw [result_work];exact after

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
