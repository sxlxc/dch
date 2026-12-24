module

public import DCH.Hull.ChartSlotPeelShelterStart
import Mathlib.Tactic

/-! The two-manager delete may release any current extractor occurrence. It retains the reserved subheap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Cell Base)
open Merger.Physical.SourceSplice (setField set_keys Chain.hasPayload)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed
open JoinDelete.Physical.ExtractorGate.Routed.Site
open JoinDelete.Physical.ExtractorMove (Local)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
open scoped Classical

namespace Shelter
variable {G h k : Rows 9} {x y x' y' : Site} {D : JoinDelete.Physical.Directory}
    {l r l₀ i j : ℕ} {pre post A B ys : List Cell} {pivot : Cell}
    {F R U : Finset Point} {live : Point → Bool} {sd d : Bool}
    {src dst next z : Entry} {w u v t : Local} {ans out : Merger.CallResult Cache}
    {slots updated : Point → List ℕ} {cost peak : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "prior_" => Shelter G h x l₀ (leaf_) slots
local notation "old_" => Signalled D h x y F slots l r l₀ (leaf_) R U sd d live
local notation "mask_" => Marked D x.heap F (leafPoints (leaf_)∪R∪U) pivot.point live src next
local notation "exit_" => Exited D h x y F slots l r l₀ pre pivot post R U sd d
  src u i j w t v x' y' ans out A B dst

theorem mark (old : old_) (shelter : prior_) (action : mask_) :
    Shelter G h (x.movedTo next.heap) l₀ (leaf_) slots := by
  have hit : pivot.point∈leafPoints (leaf_) :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  have inside := old.path.cover (Finset.mem_union_left _ (Finset.mem_union_left _ hit))
  have bit := old.path.index.mark_bits old.homes inside
  have keep : Meta x.heap next.heap := by
    rw [action.heap]
    refine ⟨by simp only [RootDelete.marked,set_keys];exact Finset.Subset.refl _,?_,?_⟩
    · exact fun _ base => bit.base base
    intro i _ off
    have ne : i≠D.base pivot.point :=
      fun eq => off _ eq.symm (old.path.index _ inside).base
    obtain ⟨row,lk,_,_⟩ := (old.path.index _ inside).base
    change x.heap.lookup (D.base pivot.point)=some row at lk
    simp [RootDelete.marked,setField,lk,Finmap.lookup_insert_of_ne,ne]
  exact ⟨shelter.shared,shelter.keeps.trans keep,shelter.separate,shelter.slots_⟩

end Shelter

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
