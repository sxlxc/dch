module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowFrame
public import DCH.Hull.ChartEpochTicketRecoveryHistory
import Mathlib.Tactic

/-! The recovery table and the marked editor occupy disjoint rows. A change in the table can be passed to the same arbitrary-height editor. -/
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

open Merger.Physical.BridgeCode (Atom)

open Merger.Physical.BridgeCode (Script assign load)
open Parametric.Outer Kinetic.Tournament
open TicketTree.Flags (Status flags)
open Grove (original Postponed tombstones)
open JournalAdapter.InPlace.Expanded (W)
namespace Recover
variable {R T : Finset Point} {ps : List Point}
abbrev depth := 9+(width+W 105)
abbrev total := depth+26+24
abbrev Machine := PointerMachine.Store total 6
abbrev Code := PointerMachine.Routine total 6
abbrev bank (u : Machine) : SplitSession.Desk := u.base (K:=24)
abbrev work (u : Machine) : WideStore 105 := SplitSession.work (bank u)

abbrev Chart (hs : Merger.Spec ops rep φ C) (j : ℕ) (s : WideStore 105) (frame : Rows 6)
    (past : Archived rep j) (a : State hs baseHeap j) (fee : ℕ) :=
  WindowEditor hs j (narrow s) frame past a fee

open Restoration (rotated)
set_option maxRecDepth 6000
theorem isolate {s : WideStore 105} (old : Chart hs j s (h ∪ frame) past a fee) (dis : h.Disjoint frame) :
    ∃base : Rows 6,s.heap=h ∪ base ∧ h.Disjoint base ∧
      ∀{t : WideStore 105} {k : Rows 6},t.extra=s.extra → t.heap=k ∪ base → k.Disjoint base →
        k.Disjoint frame ∧ Chart hs j t (k ∪ frame) past a fee := by

  obtain ⟨rows,eq,sep,restore⟩ := old.isolated
  change s.heap=rows ∪ (h ∪ frame) at eq
  obtain ⟨x,y⟩ := (Finmap.disjoint_union_right ..).mp sep
  refine ⟨rows ∪ frame,eq.trans (rotated x),(Finmap.disjoint_union_right ..).mpr ⟨x.symm,dis⟩,?_⟩
  intro t k kept heap free
  obtain ⟨l,r⟩ := (Finmap.disjoint_union_right ..).mp free
  exact ⟨r,restore (t:=narrow t) (projected_extra kept) (heap.trans (rotated l))
    ((Finmap.disjoint_union_right ..).mpr ⟨l.symm,y⟩)⟩

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
