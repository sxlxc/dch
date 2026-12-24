module

public import DCH.Hull.ChartBucketRisePatchCascadeLogReset
import Mathlib.Tactic

/-! Dispatch on the physical visibility and rank tests. Include lookups, public argument recovery, and the cursor reset in the inspection time. -/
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


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

def probeErase := Routine.seq (port 0) bank.inspect
  ((Assignment.clear (slot (bank.saved 19))).routine 6)

theorem Stored.inspect_log (old : Stored a s own rest frame c f A q fb keep)
    (arg : Argument s p) (big : 256≤j) (live : p∈a.data.live) :
    ∃t,probeErase.Runs s t (TicketTree.issueRate*(j+1)+8*j+54) s.size ∧
      Argument t p ∧ Stored a t own rest frame c f A q fb keep ∧ ProbeResult a p live t := by
  obtain ⟨scope,staged⟩ := old.housed
  have eq : s.heap=(own ∪ rest) ∪ frame := by rw [Finmap.union_assoc];exact old.heap
  have dis : (own ∪ rest).Disjoint frame := (Finmap.disjoint_union_left ..).mpr
    ⟨((Finmap.disjoint_union_right ..).mp old.dis).2,old.ext⟩
  obtain ⟨r,run,heap,arg_,held,kept,miss,leaf⟩ := staged.inspect_runs eq dis arg big live
  have next : bank.Housed a ⟨(cleared r).extra,own ∪ rest⟩ c f A (Shared own q keep) :=
    cleared_housed ⟨scope,held⟩
  have protected_ : ∀i,(∀l,bank.saved l≠i) → wires.Outside i →
      i≠wires.header.live → i≠wires.header.points → i≠wires.header.arena →
      (cleared r).extra i=s.extra i :=
    fun i hi o l m n => (cleared_keep r _ (hi 19).symm).trans (kept i hi o l m n)
  have done : ((Assignment.clear (slot (bank.saved 19))).routine 6).Runs r (cleared r) 1 r.size :=
    Assignment.runs (a:=.clear _) (s:=r) rfl
  have cap : r.size≤s.size := run.output_size
  have whole : (cleared r).heap=s.heap := heap
  refine ⟨cleared r,(Routine.seq_runs (port 0) run done).mono (by omega) (max_le le_rfl cap),?_,
    ⟨heap.trans old.heap,old.dis,old.ext,
      ⟨next.active,(protected_operands protected_ 1).trans old.serving.root,?_⟩,
      next,Function.update_self ..,(protected_degree protected_).trans old.degree_,old.archive,
      old.small,old.cut,old.saved,?_⟩,?_,?_⟩
  · exact ⟨(Function.update_of_ne (Ne.symm (slot_ne (bank.saved 19) 1)) .nil r.reg).trans arg_.1,
      (Function.update_of_ne (Ne.symm (slot_ne (bank.saved 19) 2)) .nil r.reg).trans arg_.2⟩
  · rw [protected_operands protected_ 2];exact old.serving.index
  · rw [whole,protected_operands protected_ 2];exact old.editor
  · intro w
    simp only [hiddenTest,Comparison.target,reading,cleared_check r 9 (by decide),
      cleared_check r 3 (by decide),miss]
  intro seen
  simp only [leafTest,Comparison.target,reading,cleared_check r 2 (by decide),
    cleared_check r 8 (by decide),leaf seen]

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
