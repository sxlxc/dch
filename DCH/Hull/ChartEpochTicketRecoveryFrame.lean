module

public import DCH.Hull.ChartEpochTicketStampRevive
public import DCH.Hull.ChartEpochTicketCleanLimit
public import DCH.Parametric.TicketTreeFlagsGet
import Mathlib.Tactic

/-! A caller can modify the flag dictionary while preserving the whole chart.
The chart can in turn use the dictionary as part of its frame. -/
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

abbrev depth := 9+(width+105)
abbrev total := depth+26+24
abbrev Machine := PointerMachine.Store total 6
abbrev Code := PointerMachine.Routine total 6
abbrev bank (u : Machine) : DeskState := u.base (K:=24)
abbrev work (u : Machine) : Work 105 := inside (bank u)

theorem rotated {x y z : Rows 6} (apart : x.Disjoint y) :
    x ∪ (y ∪ z)=y ∪ (x ∪ z) := by
  rw [←Finmap.union_assoc,Finmap.union_comm_of_disjoint apart,Finmap.union_assoc]

theorem isolate (old : StampedChart hs j s (h ∪ frame) past a cap fee) (dis : h.Disjoint frame) :
    ∃base : Rows 6,s.heap=h ∪ base ∧ h.Disjoint base ∧
      ∀{t : Work 105} {k : Rows 6},t.extra=s.extra → t.heap=k ∪ base → k.Disjoint base →
        k.Disjoint frame ∧ StampedChart hs j t (k ∪ frame) past a cap fee := by
  cases old with
  | initial cold eq clear =>
    refine ⟨frame,eq,dis,?_⟩
    intro t k kept heap sep
    refine ⟨sep,.initial ⟨?_,?_⟩ heap clear⟩ <;> rw [kept]
    · exact cold.level
    · exact cold.empty
  | @live a rows c f A eq sep active pair =>
    obtain ⟨x,y⟩ := (Finmap.disjoint_union_right ..).mp sep
    refine ⟨rows ∪ frame,eq.trans (rotated x),(Finmap.disjoint_union_right ..).mpr ⟨x.symm,dis⟩,?_⟩
    intro t k kept heap free
    obtain ⟨l,r⟩ := (Finmap.disjoint_union_right ..).mp free
    exact ⟨r,.live (heap.trans (rotated l)) ((Finmap.disjoint_union_right ..).mpr ⟨l.symm,y⟩)
      (active.same kept) pair⟩

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
