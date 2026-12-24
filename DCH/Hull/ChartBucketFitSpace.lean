module

public import DCH.Hull.ChartBucketFitMaintain
import Mathlib.Tactic

/-! Keeping an explicit input list in each secondary chart means its
reserved capacity is at most seven times the number of owned records.
This bounds installation space even after the page set has grown. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


theorem slot_space {j} (old : SecondaryHeader.At h j slot.header slot.image slot.history) :
    2+7*slot.image.points.card≤7*(slot.region j).card := by
  have points : slot.image.points.card=slot.image.inputs.length :=
    Incremental.ResidentBase.points_card old.state.input
  have length : (Incremental.InputRows.names slot.image.inputs).card=slot.image.inputs.length := by
    simp [Incremental.InputRows.names,List.toFinset_card_of_nodup old.state.input.unique]
  have input : Incremental.InputRows.names slot.image.inputs⊆slot.image.rows :=
    Finset.subset_union_left
  have enough := Finset.card_le_card input
  have off : j∉SecondaryHeader.names slot.image slot.header :=
    fun mem => (Finset.mem_insert.mp mem).elim old.distinct old.resident_external
  rw [ResidentFleet.Slot.region,Finset.card_insert_of_notMem off,SecondaryHeader.names,
    Finset.card_insert_of_notMem old.header_external]
  omega

theorem space_le (old : At c h m epoch) : c.space h m≤7*h.keys.card := by
  have reg : ResidentFleet.region c.pages m⊆h.keys :=
    fun _ hi => old.joint.live (Finset.mem_union_left _ hi)
  have total : BucketMemory.Native.capacity c.pages m≤7*(ResidentFleet.region c.pages m).card := by
    rw [ResidentFleet.region,Finset.card_biUnion (fun _ hi _ hj ne => old.joint.fleet.apart _ hi _ hj ne),Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => slot_space (slot:=m i) (old.joint.fleet.slots _ hi))
  have storage : BucketMemory.Native.storage c.registry⊆h.keys :=
    fun _ hi => old.joint.live (Finset.mem_union_right _ hi)
  have eq : h.keys\ResidentFleet.region c.pages m=(h.keys\c.area m)∪BucketMemory.Native.storage c.registry := by
    ext i
    have off : i∈BucketMemory.Native.storage c.registry → i∉ResidentFleet.region c.pages m :=
      fun hi => Finset.disjoint_left.mp old.joint.apart hi
    have yes : i∈BucketMemory.Native.storage c.registry → i∈h.keys := fun hi => storage hi
    simp only [Finset.mem_sdiff,Config.area,BucketMemory.Native.area,Finset.mem_union];tauto
  have dis : Disjoint (h.keys\c.area m) (BucketMemory.Native.storage c.registry) := by
    exact Finset.disjoint_left.mpr fun i hi mem => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_right _ mem)
  have count := Finset.card_sdiff_add_card_eq_card reg
  rw [eq,Finset.card_union_of_disjoint dis] at count
  unfold Config.space BucketMemory.Native.overhead Config.area at *
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
