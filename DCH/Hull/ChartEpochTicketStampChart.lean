module

public import DCH.Hull.ChartEpochTicketCleanStamp
public import DCH.Hull.ChartEpochTicketRooted
import Mathlib.Tactic

/-! A chart whose archived trees and physical owner flags are retained between requests. -/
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


open Slot.Primary.Grove (Archived original)
variable {past : Archived rep j}
inductive StampedChart (hs : Merger.Spec ops rep φ C) (j : ℕ) (s : Work 105) (frame : Rows 6)
    (roots : Archived rep j) : State hs baseHeap j → ℕ → ℕ → Prop where
  | initial (old : Cold s j) (eq : s.heap=frame) (clear : roots=original (startState hs j)) :
      StampedChart hs j s frame roots (startState hs j) 0 0
  | live {a : State hs baseHeap j} {h : Rows 6} {c : Config} {f : Fleet} {A : ArchiveRows}
      (eq : s.heap=h ∪ frame) (apart : h.Disjoint frame) (old : Stamped a s h c f A roots)
      (pair : PairedRoot a.data.idx) :
      StampedChart hs j s frame roots a (c.space h f) (c.potential f a.data.idx)

theorem StampedChart.low (start : StampedChart hs j s frame past a cap fee) :
    Low hs j s frame a cap fee := by
  cases start with
  | initial cold eq _ => exact .initial cold eq
  | live eq dis active pair => exact .live eq dis active.serving pair

theorem Stamped.same (old : Stamped a s h c f A past) (same : t.extra=s.extra) :
    Stamped a t h c f A past := by
  refine ⟨?_,?_,?_⟩ <;> rw [same]
  · exact old.stored
  · exact old.root
  · exact old.index

theorem StampedChart.argument (old : StampedChart hs j s frame past a cap fee) (p : Point) :
    StampedChart hs j (nextRequest s p) frame past a cap fee := by
  cases old with
  | initial cold eq clear =>
    refine .initial ⟨?_,?_⟩ eq clear <;> rw [next_private]
    · exact cold.level
    · exact cold.empty
  | live eq dis active pair => exact .live eq dis (active.same (next_private s p)) pair


end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
