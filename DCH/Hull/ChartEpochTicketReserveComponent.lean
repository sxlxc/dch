module

public import DCH.Hull.ChartEpochTicketArenaIsolation
public import DCH.Hull.ChartEpochTicketReserveGuard
import Mathlib.Tactic

/-! Index a represented chart by the foreign addresses. Inactive reserved cells may also be part of the logical frame. -/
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



def Component (D : Finset ℕ) (u : Machine) (past : Archived rep j)
    (a : State hs baseHeap j) (cap fee : ℕ) (R : Finset Point) (n : ℕ) :=
  ∃frame,D⊆frame.keys ∧ Ready u frame past a cap fee R n

variable {foreign outside : Finset ℕ}

theorem Component.transfer (ok : Component foreign u past a cap fee R n)
    (regs : Held u v) (ext_ : outside⊆v.heap.keys)
    (keep : ∀i∉foreign,∀r,u.heap.lookup i=some r → v.heap.lookup i=some r ∧ i∉outside) :
    Component outside v past a cap fee R n := by
  obtain ⟨frame,guarded,old⟩ := ok
  obtain ⟨rows,heap,dis,restore⟩ := old.isolated
  have seen (i : ℕ) (hi : i∈rows) : v.heap.lookup i=rows.lookup i ∧ i∉outside := by
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
    have in_ : u.heap.lookup i=some r := by rw [heap,Finmap.lookup_union_left hi,rd]
    obtain ⟨next,no⟩ := keep i (fun hit => dis i hi (guarded hit)) _ in_
    exact ⟨next.trans rd.symm,no⟩
  let after_ := mask v.heap rows.keys
  have keys : after_.keys=v.heap.keys \ rows.keys := mask_keys ..
  refine ⟨after_,?_,restore regs ?_ ?_⟩
  · intro i hi
    rw [keys]
    exact Finset.mem_sdiff.mpr ⟨ext_ hi,fun h => (seen i h).2 hi⟩
  · apply Finmap.ext_lookup
    intro i
    by_cases hit : i∈rows
    · rw [Finmap.lookup_union_left hit]
      exact (seen i hit).1
    rw [Finmap.lookup_union_right hit,show after_=mask _ _ from rfl,mask_lookup,ite_eq_right (show i∉rows.keys from hit)]
  intro i m h
  change i∈after_.keys at h
  rw [keys] at h
  exact (Finset.mem_sdiff.mp h).2 m

theorem held_of_reg (eq : v.reg=u.reg) : Held u v :=
  ⟨Stable.chart (fun _ => congrFun eq _),congrFun eq _,congrFun eq _,congrFun eq _⟩


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
