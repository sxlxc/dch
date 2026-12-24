module

public import DCH.Hull.ChartSlotGroveIndexDisjoint
public import DCH.Hull.ChartSlotGroveIndexOthers
public import DCH.Hull.ChartSlotGroveCover
import Mathlib.Tactic

/-! The charged erase and packet call leaves every occupied slot represented, including blocks whose deletion exposed an empty thread. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Outer Catalog Kinetic.Tournament
variable {V : Type} {D' : ℕ → ℕ} {hp : VerticalHeap V D'}
  {db : Slot.Table (epochHeight j)} {m : Rows 6}

open Lift (erased_present erased_target)
open Lift.Owner (removedLines)
variable {p : Point} {a : Tagged hs hp j} {big : 256≤j} {live : p∈a.data.live}
  {s t : Descent.Machine} {x : Merger.Physical.Cell} {n time : ℕ} {xs : List (Finset Point)}

namespace Upward

theorem Shipment.peer (receipt : Shipment hs m.keys d p H node x (removedLines a p live) n s t J xs time)
    {r : Route (epochHeight j)} (hr : r∈a.data.frame.epoch.head.ranks.flatten)
    (ne : r≠Slot.target a p live)
    (tree : Family hs m.keys ∅ d H (a.data.frame.epoch.head.blocks.get r) i A) :
    Family hs m.keys ∅ d J (a.data.frame.epoch.head.blocks.get r) i A :=
  receipt.other_family tree (disjoint_target a p live r hr ne)

theorem Shipment.cover (receipt : Shipment hs m.keys d p H node x (removedLines a p live) n s t J xs time)
    (prior : Cover a d db m H) (ptr : (content m db (Slot.target a p live)).block=.ptr node)
    (restored : ∃Y,Family hs m.keys ∅ d J ((BlockState.primary hs).erase
      (a.data.frame.epoch.head.blocks.get (Slot.target a p live)) p).ret node Y) :
    Cover (a.erase p big live).ret d db m J := by
  obtain ⟨ranks,_,others⟩ := erase_order a p big live
  intro i hi
  rw [ranks] at hi
  by_cases eq : i=Slot.target a p live
  · subst i
    obtain ⟨Y,tree⟩ := restored
    refine ⟨erased_present a p big live,node,Y,ptr,?_⟩
    rw [erased_target]
    exact tree
  rw [others _ eq]
  obtain ⟨present,z,Y,ptr,tree⟩ := prior i hi
  exact ⟨present,z,Y,ptr,receipt.peer hi eq tree⟩

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
