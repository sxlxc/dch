module

public import DCH.Hull.ChartBucketRisePatchTicketMarkedInsert
public import DCH.Hull.ChartEpochTicketCleanCarry
public import DCH.Hull.ChartEpochTicketSessionTrace
import Mathlib.Tactic

/-! A mixed stream can be admitted using only the logical states and a proof-side superset of the hidden tickets. Evaluation does not search this set. Durations are charged to the corresponding insertion or erasure. -/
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


open Slot.Primary.Grove (Archived original)
open Slot.Primary.Grove.Historical (Fresh)
variable {past target : Archived rep j}


open Slot.Primary.Grove.Cleanup (perPath)
open LowHistory (Request issued)
open Mixed.Forest (Execution)
open DeferredEdits (suspended)
variable {big : 256≤j} {R T : Finset Point} {xs : List Request} {del : Bool}


def command (del : Bool) := if del then remove else insertMarked

def cost (hs : Merger.Spec ops rep φ C) (N M j n : ℕ) (del : Bool) :=
  if del then cleanBase hs N M j+perPath n else (insertRate hs N M+18)*(j+1)

def total (hs : Merger.Spec ops rep φ C) (N M j n : ℕ) (xs : List Request) :=
  (xs.map fun r => cost hs N M j n r.1).sum

inductive RequestStep (big : 256≤j) (n : ℕ) (a : State hs baseHeap j) (R : Finset Point) :
    Request → State hs baseHeap j → Finset Point → Prop where
  | add (p : Point) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
      (new_ : p∉R) (none : a.data.idx.tree.root≠.empty →
        NoSplits (a.add p big room fresh).ret a.data.idx (emitAdd a p big room fresh).journal.ret) :
      RequestStep big n a R (false,p) (a.add p big room fresh).ret R
  | erase (p : Point) (live : p∈a.data.live) (allowed : Permitted a p big live n) :
      RequestStep big n a R (true,p) (a.erase p big live).ret
        (suspended (a.data.live.erase p) (Insert.insert p R))

inductive Enabled (big : 256≤j) (n : ℕ) : State hs baseHeap j → Finset Point → List Request → Prop where
  | nil {a : State hs baseHeap j} {R} : Enabled big n a R []
  | step {a b : State hs baseHeap j} {R T x xs} (move : RequestStep big n a R x b T)
      (tail : Enabled big n b T xs) : Enabled big n a R (x::xs)

theorem RequestStep.effect (go : RequestStep big n a R (del,p) b T) :
    b.data.live=(editOp del p).apply a.data.live ∧ b.data.count=editsCount del a.data.count := by
  cases go with
  | add p room fresh =>
    have right := a.add_ok p big room fresh base_mono
    exact ⟨right.2.1,right.1⟩
  | erase p live =>
    have right := a.erase_ok p big live base_mono
    exact ⟨right.2.1,right.1⟩

theorem MarkedEditor.change (old : MarkedEditor hs j s frame past a fee)
    (heap : t.heap=s.heap) (regs : t.extra=s.extra) :
    MarkedEditor hs j t frame past a fee := by
  cases old with
  | initial cold eq =>
    refine .initial ⟨?_,?_⟩ (heap.trans eq) <;> rw [regs]
    · exact cold.level
    · exact cold.empty
  | active stored live => exact .active (stored.relocate heap regs) live

theorem MarkedEditor.readable (old : MarkedEditor hs j s frame past a fee) :
    Readable a s.heap (s.extra (operand 105 1)) := by
  cases old with
  | initial cold eq => exact (Low.initial (hs:=hs) cold eq).readable
  | active stored _ =>
    exact stored.serving.readable (frame:=frame) (by rw [Finmap.union_assoc];exact stored.heap)

set_option maxRecDepth 4096 in
theorem MarkedEditor.command_runs
    (old : MarkedEditor hs j s frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (inside : DeferredEdits.Within a past R) (go : RequestStep big n a R (del,p) b T) :
    ∃t fresh price time,
      (command del).Runs (nextRequest s p) t time (s.size+time) ∧
      MarkedEditor hs j t frame fresh b price ∧ DeferredEdits.Within b fresh T ∧
      time+cleanCredit N M n b price fresh≤
        cleanCredit N M n a fee past+cost hs N M j n del := by
  cases go with
  | add p room fresh absent none =>
    obtain ⟨t,h,new_,price,time,run,_,_,done,_,same,paid⟩ :=
      (old.argument p).insert_point limit compareTime n p big room fresh (next_argument s p)
        (fun h => absent (inside.pending h)) none
    exact ⟨t,new_,price,time,run,done,
      DeferredEdits.within_of_pending (by rw [same];exact inside.pending),paid⟩
  | erase p live permit =>
    obtain ⟨t,h,new_,price,time,run,_,_,done,_,less,paid⟩ :=
      (old.argument p).remove_point limit compareTime p big live (next_argument s p) permit
    have bound := (inside.remove big live less).shrink done.history
    rw [erased_live] at bound
    exact ⟨t,new_,price,time,run,done,bound,paid⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
