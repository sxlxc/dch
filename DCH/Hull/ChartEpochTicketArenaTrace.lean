module

public import DCH.Hull.ChartEpochTicketArenaCalls
import Mathlib.Tactic

/-! Every existing six-field call sequence gives one tracked physical execution and a sweep allowance. -/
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

set_option maxRecDepth 6000 in
theorem simulate (seq : Restoration.Calls j peak S u v time actions)
    (old : Listed source caller) (init : logical source=u) :
    ∃t,Calls j peak S source t (18*time) actions ∧
      logical t=v ∧ Listed t caller ∧
      18*time+payment t caller≤payment source caller+22*time := by
  induction seq generalizing source with
  | done small =>
    rw [←init,logical_size] at small
    exact ⟨source,.done small,init,old,by omega⟩
  | @update S u v y d p m n xs run _ ih =>
    rw [←init] at run
    obtain ⟨t,go,read,held,bound⟩ := invoke old run
    obtain ⟨z,tail,final_,kept,charge⟩ := ih held read
    rw [Nat.mul_add]
    exact ⟨z,.update go tail,final_,kept,by omega⟩
  | vertical q run heap reply correct _ ih =>
    rw [←init] at run
    obtain ⟨t,go,read,held,_⟩ := invoke old run
    obtain ⟨z,tail,final_,kept,charge⟩ := ih held read
    have same : (logical t).heap=(logical source).heap := by rw [init,read,heap]
    refine ⟨z,.vertical q go same ?_ correct tail,final_,kept,?_⟩
    · rw [read];exact reply
    rw [show payment source caller=payment t caller by rw [payment,payment,height same]]
    exact charge
  | contact p run heap reply correct _ ih =>
    rw [←init] at run
    obtain ⟨t,go,read,held,_⟩ := invoke old run
    obtain ⟨z,tail,final_,kept,charge⟩ := ih held read
    have same : (logical t).heap=(logical source).heap := by rw [init,read,heap]
    refine ⟨z,.contact p go same ?_ correct tail,final_,kept,?_⟩
    · rw [read];exact reply
    rw [show payment source caller=payment t caller by rw [payment,payment,height same]]
    exact charge

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
