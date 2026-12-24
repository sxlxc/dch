module

public import DCH.Hull.ChartSlotPeelShelterMark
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

theorem exit_held (shelter : prior_) (act : exit_) :
    Shelter G (restricted h w.heap) (x'.movedTo dst.heap) l₀ (pre++post)
      (added (added slots A) B) := by
  have first : Meta G w.heap := shelter.keeps.keep <| by
    intro i hi
    rw [act.removed.rows _ (fun hit => shelter.separate _ hit hi),act.removed.descent.entry]
  have shared : G.keys⊆(restricted h w.heap).keys :=
    fun _ hi => restricted_keys.mpr ⟨shelter.shared hi,first.keys hi⟩
  have stable (i) (hi : i∈G.keys) :=
    act.passed.rows i ⟨first.keys hi,
      act.before.pair.left.1 i (shelter.shared hi),act.before.pair.right.1 i (shelter.shared hi)⟩
  have middle : Meta G v.heap := first.keep (fun i hi => (stable i hi).2.1)
  have freshA (a) (ha : a∈A) : a.addr∉G.keys :=
    fun hi => (stable _ hi).2.2.1 (List.mem_map_of_mem ha)
  have freshB (b) (hb : b∈B) : b.addr∉G.keys :=
    fun hi => (stable _ hi).2.2.2 (List.mem_map_of_mem hb)

  obtain ⟨mid,fr,_,after_,_⟩ := act.posted.change
  have changed := middle.batch fr shelter.slots_ freshA (fun _ ha =>
    (Chain.hasPayload act.posted.before.lower.chain ha).2)
  have flags := shelter.slots_.grow freshA
  have updated := changed.batch after_ flags freshB (fun _ hb =>
    (Chain.hasPayload (act.posted.before.upper.afterBatch
      (by rw [←act.posted.before.state.pair.same];exact fr)).chain hb).2)
  refine ⟨shared,updated,?_,flags.grow freshB⟩
  intro j hj
  apply shelter.separate
  simp only [List.map_append,List.map_cons,List.mem_cons,List.mem_append] at hj ⊢
  tauto
end Shelter

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
