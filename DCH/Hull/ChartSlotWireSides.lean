module

public import DCH.Hull.ChartSlotWireWalk
import Mathlib.Tactic

/-! Derive the side tests and source targets directly from the two merger creation receipts, including the empty extractor side. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open JoinDelete
variable {S T : Finset Point} {dir : ℕ}

theorem ordered {H : Rows 9} (ok : JoinVisibility.HullList d H S X) : Ordered X := by
  have sorted := upperChain_increasing S
  rw [←ok.points] at sorted
  rw [List.pairwise_map] at sorted;exact sorted

theorem sorted_pair (lhs : JoinVisibility.HullList d H S A)
    (rhs : JoinVisibility.HullList d H T B) : ∀b,Ordered (pair A B b) := by
  intro b;cases b
  · exact ordered lhs
  · exact ordered rhs

theorem chosen (lhs : JoinVisibility.HullList d H S X)
    (ok : JoinVisibility.HullList d K (S∪T) Y)
    (cache : JoinFork.Cache H K (inputsAt side S T) dir Y)
    (dis : Disjoint S T) (hy : y∈Y) (mem : y.point∈S) :
    sideTag K y side ∧ ∃x∈X,x.point=y.point ∧ x.base=y.base := by
  have hit : y.point∈UpperChain (S∪T) := ok.points ▸ List.mem_map_of_mem hy
  have pt : y.point∈UpperChain S :=
    mem_upperChain.mpr (mem_vertexFinset.mp (visible_in_child Finset.subset_union_left mem
      (mem_vertexFinset.mpr (mem_upperChain.mp hit))))
  obtain ⟨tag,rd,test_⟩ := ForkPath.direction cache.ready dis pt
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (lhs.points.symm ▸ pt : y.point∈X.map Merger.Physical.Cell.point)
  refine ⟨⟨_,tag,cache.locators _ hy,Merger.Physical.SourceSplice.Extends.read cache.after_ rd,test_⟩,
    x,hx,eq,?_⟩
  exact (lhs.handles _ hx).trans ((congrArg d.base eq).trans (ok.handles _ hy).symm)

theorem lower (lhs : JoinVisibility.HullList d H S A)
    (rhs : JoinVisibility.HullList d H T B) (ok : JoinVisibility.HullList d K (S∪T) Y)
    (cache : JoinFork.Cache H K (inputsAt false S T) dir Y)
    (dis : Disjoint S T) : Aligned K (pair A B) Y := by
  intro y hy
  have hit : y.point∈UpperChain (S∪T) := ok.points ▸ List.mem_map_of_mem hy
  rcases Finset.mem_union.mp (upperVertices_subset _ (mem_upperChain.mp hit)) with m|m
  · exact ⟨false,chosen (side:=false) lhs ok cache dis hy m⟩
  · rw [Finset.union_comm] at ok
    exact ⟨true,chosen (side:=true) rhs ok cache dis.symm hy m⟩

theorem upper (lhs : JoinVisibility.HullList d K S A)
    (ok : JoinVisibility.HullList d K S Y)
    (cache : JoinFork.Cache H K (inputsAt false S ∅) dir Y) : Aligned K (pair A []) Y := by
  intro y hy
  have hit : y.point∈UpperChain S := ok.points ▸ List.mem_map_of_mem hy
  obtain ⟨tag,rd,test_⟩ := ForkPath.direction (side:=false) cache.ready (Finset.disjoint_empty_right S) hit
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (lhs.points.symm ▸ hit : y.point∈A.map Merger.Physical.Cell.point)
  exact ⟨false,⟨_,tag,cache.locators _ hy,Merger.Physical.SourceSplice.Extends.read cache.after_ rd,test_⟩,
    x,hx,eq,(lhs.handles _ hx).trans ((congrArg d.base eq).trans (ok.handles _ hy).symm)⟩

theorem Aligned.more {a} (prior : Aligned H a Y) (edit : Scanned H K X) : Aligned K a Y := by
  intro y hy
  obtain ⟨b,tag,data⟩ := prior y hy
  exact ⟨b,edit.tag tag,data⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
