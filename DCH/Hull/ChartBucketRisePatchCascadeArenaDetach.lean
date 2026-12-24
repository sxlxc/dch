module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditSpace
public import DCH.Hull.ChartEpochTicketReserveMounted
import Mathlib.Tactic

/-! A marked editor depends only on its own six-field rows and private registers. Its caller rows may be exchanged between calls. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical
open Buckets (Config Fleet)
open Buckets.Renew.JournalAdapter (Work)
open Slot.Primary.Grove (Archived original)
open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
local notation "slots_" => Buckets.Renew.JournalAdapter.InPlace.Expanded.W 105
variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j N M n fee : ℕ}
  {a b : State hs baseHeap j} {past : Archived rep j} {R T : Finset Point}
  {frame : Rows 6} {big : 256≤j} {p : Point} {del : Bool}
set_option maxRecDepth 6000


variable {s t : Work 105} {own rest extra : Rows 6} {c : Config} {f : Fleet} {A : ArchiveRows}
  {q : Rows 6} {fb : Slot.Primary.Lift.FallbackRow} {keep : BlockImage j → Prop}

theorem Stored.reframe
    (old : Stored a s own rest frame c f A q fb keep)
    (live : a.data.idx.tree.root ≠ .empty)
    (regs : t.extra=s.extra) (eq : t.heap=(own ∪ rest) ∪ extra) (dis : (own ∪ rest).Disjoint extra) :
    Stored a t own rest extra c f A q fb keep := by
  rw [Finmap.union_assoc] at eq
  obtain ⟨outer,ext⟩ := (Finmap.disjoint_union_left ..).mp dis
  have sep := (Finmap.disjoint_union_right ..).mpr
    ⟨((Finmap.disjoint_union_right ..).mp old.dis).1,outer⟩
  refine ⟨eq,sep,ext,⟨?_,?_,?_⟩,?_,?_,?_,old.archive,old.small,old.cut,old.saved,?_⟩
  · rw [regs];exact old.serving.active
  · rw [regs];exact old.serving.root
  · rw [regs];exact old.serving.index
  · rw [regs];exact old.housed
  · rw [regs];exact old.stop
  · rw [regs];exact old.degree_
  rw [regs]
  refine .resume ((old.endpoint live).reframe ?_ ?_)
  · intro i r rd
    rw [eq,Finmap.lookup_union_right (show i∉own from
      fun hi => sep i hi (Finmap.mem_of_lookup_eq_some rd))]
    exact rd
  rw [masked_frame old.heap old.dis,masked_frame eq sep]
  exact fun _ _ rd => rd

theorem MarkedEditor.isolated (old : MarkedEditor hs j s frame past a fee) :
    ∃h, s.heap=h ∪ frame ∧ h.Disjoint frame ∧
      ∀ {t : Work 105} {extra : Rows 6}, t.extra=s.extra → t.heap=h ∪ extra → h.Disjoint extra →
        MarkedEditor hs j t extra past a fee := by
  cases old with
  | initial cold eq =>
    refine ⟨∅,by simpa using eq,by intro i h;exact (Finmap.notMem_empty h).elim,?_⟩
    intro t e regs heap _
    refine .initial ⟨?_,?_⟩ (by simpa using heap) <;> rw [regs]
    · exact cold.level
    · exact cold.empty
  | active stored live =>
    refine ⟨_,by rw [Finmap.union_assoc];exact stored.heap,
      (Finmap.disjoint_union_left ..).mpr
        ⟨((Finmap.disjoint_union_right ..).mp stored.dis).2,stored.ext⟩,?_⟩
    exact fun regs eq dis => .active (stored.reframe live regs eq dis) live

namespace SplitSession.Allocated
variable {u v : Desk} {foreign outside : Finset ℕ}

def Component (foreign : Finset ℕ) (u : Desk) (past : Archived rep j)
    (a : State hs baseHeap j) (fee : ℕ) :=
  ∃frame, foreign ⊆ frame.keys ∧ MarkedEditor hs j (core u) frame past a fee

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
