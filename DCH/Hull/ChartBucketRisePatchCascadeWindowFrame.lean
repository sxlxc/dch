module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowInsert
import Mathlib.Tactic

/-! Frame the window editor and expose its existing read-only view. -/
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

theorem Stored.forget_labels (old : Stored a s own rest frame c f A q fb (Stamped a past)) :
    Stored a s own rest frame c f A q fb (StoredMarks a past) := by
  obtain ⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,ok,guard_,fleet,
    ⟨marks,_⟩,shared⟩ := old.housed
  exact ⟨old.heap,old.dis,old.ext,old.serving,
    ⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,ok,guard_,fleet,marks,shared⟩,
    old.stop,old.degree_,old.archive,old.small,old.cut,old.saved,old.editor⟩

theorem WindowEditor.read (old : WindowEditor hs j s frame past a fee) :
    MarkedEditor hs j s frame past a fee := by
  cases old with
  | initial init eq => exact .initial init eq
  | active stored live => exact .active stored.forget_labels live

theorem WindowEditor.isolated (old : WindowEditor hs j s frame past a fee) :
    ∃h, s.heap=h ∪ frame ∧ h.Disjoint frame ∧
      ∀ {t : Work 105} {extra : Rows 6}, t.extra=s.extra → t.heap=h ∪ extra → h.Disjoint extra →
        WindowEditor hs j t extra past a fee := by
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

theorem WindowEditor.change (old : WindowEditor hs j s frame past a fee)
    (heap : t.heap=s.heap) (regs : t.extra=s.extra) :
    WindowEditor hs j t frame past a fee := by
  cases old with
  | initial cold eq =>
    refine .initial ⟨?_,?_⟩ (heap.trans eq) <;> rw [regs]
    · exact cold.level
    · exact cold.empty
  | active stored live => exact .active (stored.relocate heap regs) live

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
