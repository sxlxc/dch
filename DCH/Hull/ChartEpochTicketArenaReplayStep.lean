module

public import DCH.Hull.ChartEpochTicketArenaRead
import Mathlib.Tactic

/-! Actual replay of the retired point stream, using one tracked insertion per coordinate. -/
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
open Slot.Primary.Lift hiding Host logical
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

open Maintenance Perturb Filter
variable {η : ℝ}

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


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}

namespace Tracked
open ArenaChart
variable {caller : Rows 8} {source dest : Memory8}


namespace Rebuild

variable {head_ cur tail : Word}
theorem finished (source : Memory8) (head_ : Word) :
    restore.Runs (source.extend (stream head_ .nil)) (source.extend (closed head_)) 5 source.size := by
  let s := source.extend (stream head_ .nil)
  let t := source.extend (closed head_)
  have done_ : stop.Runs s t 1 source.size := by
    have next : s.put (pos 3) (.scalar 1)=t := by
      unfold s t
      rw [save]
      exact congrArg source.extend (by funext i;fin_cases i <;> rfl)
    rw [←next]
    exact Assignment.runs (a:=.constant 1 (pos 3)) (s:=s) rfl
  have yes : (Comparison.equal (pos 2) (pos 3)).target s=some true := by
    simp [s,Comparison.target,load_slot,stream]
  have end_ : (Comparison.equal (pos 1) (pos 2)).target s=some true := by
    simp [s,Comparison.target,load_slot,stream]
  have no : (Comparison.equal (pos 2) (pos 3)).target t=some false := by
    simp [t,Comparison.target,load_slot,closed]
  have hit := Routine.branch_runs (Q:=restoreOne) end_ done_
  have last : restore.Runs t t 1 t.size := Routine.while_done no
  exact (Routine.while_step yes hit last).mono le_rfl
    (by simp [show s.size=source.size from rfl,show t.size=source.size from rfl])

theorem step (head_ : Word) (live : cur≠.nil)
    (scan : fetch.exec (source.extend (stream head_ cur))=
      some ((input source p).extend (stream head_ tail)))
    (ins : (write false).Runs (input source p) dest time (source.size+count))
    {out : Memory8} {m : ℕ}
    (rest : restore.Runs (dest.extend (stream head_ tail)) (out.extend (closed head_))
      m (dest.size+m)) (low : count≤time) :
    restore.Runs (source.extend (stream head_ cur)) (out.extend (closed head_))
      (time+10+m) (source.size+(time+10+m)) := by
  let s := source.extend (stream head_ cur)
  have yes : (Comparison.equal (pos 2) (pos 3)).target s=some true := by
    simp [s,Comparison.target,load_slot,stream]
  have hit : (Comparison.equal (pos 1) (pos 2)).target s=some false := by
    simp [s,Comparison.target,load_slot,stream,live]
  have load_ : (fetch.code 0).Runs s ((input source p).extend (stream head_ tail)) 6 source.size :=
    (fetch.sound _ scan).1
  have start : restoreOne.Runs s (dest.extend (stream head_ tail)) (6+1+time)
      (source.size+count) :=
    (Routine.seq_runs 0 load_ ((write false).bank_runs (stream head_ tail) ins)).mono le_rfl
      (by omega)
  have one := Routine.branch_runs (P:=stop) hit start
  have sz : s.size=source.size := rfl
  have ze : (dest.extend (stream head_ tail)).size=dest.size := rfl
  have le := ins.output_size
  exact (Routine.while_step yes one rest).mono (by omega) (by omega)

end Rebuild

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
