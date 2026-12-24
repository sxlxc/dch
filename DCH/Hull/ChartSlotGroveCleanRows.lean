module

public import DCH.Hull.ChartSlotGroveDeferredMarked
public import DCH.Hull.ChartSlotGroveTableSurvivors
public import DCH.Hull.ChartSlotGroveTableReturn
public import DCH.Hull.ChartSlotGroveTableKeys
import Mathlib.Tactic

/-! Preserve rank slots and base coordinates across a whole sequence of recursive deletions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open Merger.Physical (Cell head)
open Merger.Physical.SourceSplice (Thread)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program Ready)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Merger.Physical.Cell} {S T L : Finset Point} {p : Point} {x y z : Merger.Physical.Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

open Merger.Physical (Extends)
open Epoch.Group Group.Native
open Prepare.Operand.Index (From same_cells)
open Upward (External)
variable {b : Bill} {bs : List Bill}


/-- The information read by the publisher, independent of the number of
deletions used to produce the live interval. -/
structure Arrival (m : Rows 6) (d : JoinDelete.Physical.Directory) (p : Point)
    (H : Rows 9) (node : ℕ) (S : Finset Point) (s t : Machine) (J : Rows 9) : Prop where
  output : Window d p S node (Upward.output t J)
  saved : Hands s t
  stable : ∀{q : Point},Upward.readable d H q → Upward.readable d J q
  rank : Over m H → Over m J
  keys : H.keys⊆J.keys
  retain : From H J node p

theorem single {xs : List (Finset Point)} {time : ℕ}
    (go : Shipment hs m.keys d p H node x S n s t J xs time) :
    Arrival m d p H node S s t J :=
  ⟨go.output,go.saved,go.stable,go.over,go.keys,go.retain⟩

theorem History.read (go : History hs ranks d node L H J S T bs)
    (h : Upward.readable d H p) : Upward.readable d J p := by
  induction go with
  | nil => exact h
  | erase first _ _ _ ih =>
    obtain ⟨_,_,_,_,delivery,_⟩ := first.issued
    exact ih (delivery.stable h)

theorem History.over (go : History hs m.keys d node L H J S T bs)
    (h : Over m H) : Over m J := by
  induction go with
  | nil => exact h
  | erase first _ _ _ ih =>
    obtain ⟨_,_,_,_,delivery,_⟩ := first.issued
    exact ih (delivery.over h)

theorem History.keys (go : History hs ranks d node L H J S T bs) : H.keys⊆J.keys := by
  induction go with
  | nil => exact Finset.Subset.refl _
  | erase first _ _ _ ih =>
    obtain ⟨_,_,_,_,delivery,_⟩ := first.issued
    exact delivery.keys.trans ih

theorem Fulfilled.arrival (go : Fulfilled hs m.keys d node p L s H X l t J r b bs)
    (prior : Thread H node X) : Arrival m d p H node (l.lines ∩ L) s t J := by
  obtain ⟨_,_,first,rest,ext,_⟩ := go.trace
  obtain ⟨_,_,_,_,delivery,_⟩ := first.issued
  refine ⟨go.output,go.saved,?_,?_,?_,?_⟩
  · intro q h
    obtain ⟨a,c⟩ := rest.read (delivery.stable h)
    exact ⟨Merger.Physical.SourceSplice.Extends.read ext a,
      Merger.Physical.SourceSplice.Extends.read ext c⟩
  · exact fun h => (rest.over (delivery.over h)).more ext
  · intro i hi
    exact JoinDelete.Physical.JoinFork.extends_mem ext (rest.keys (delivery.keys hi))
  · obtain ⟨Y,forest,kept⟩ := go.covered
    intro A start B stop y hy ne
    rw [←same_cells prior start] at hy
    rw [←same_cells forest.current.thread stop]
    exact kept y hy ne

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Cleanup
