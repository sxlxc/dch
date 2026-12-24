module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Columns
public import DCH.Unified.Merger.PhysMergerFinal.PatchSpan
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.QueueSpace
public import DCH.Unified.Merger.TwoPhaseEngine.FrontNodes
import Mathlib.Tactic

/-! At most 17 clear columns on each side, plus the packet and its
two original neighbors. This bound is independent of the number of
vertices hidden under any shortcut. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Launch (oldInner edited family)
open Refine (LaneAccess Job Straddles occupancy probes)
open Mixed.Sweep (Item)
open Refresh (Packet Parcel Former Aligned Task)
open Cursor (along)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params} {a : Enclosed w t}
  {g : Heap} {plans : List (Packet w τ)} {prior : List (Former w τ)} {j : Task w τ}

theorem width (a : Enclosed w t) (surf : Ribbon.Surface w.data b w.ext τ (edited w τ) (Launch.family w τ)) :
    Ribbon.Exposed (w.data.lane b) a.left ∧ Ribbon.Exposed (w.data.lane b) a.right ∧
    (columns (w.data.lane b) τ a.left a.right).length ≤ xs.length + 104 := by
  have lane := surf.lane
  have inj : Unique (w.data.lane b) := front_addr_injective w.post b
  obtain ⟨pre,tail,_,span⟩ := w.post.model.span
  have seq : w.data.lane b = pre ++ (w.lo :: (w.vs ++ w.hi :: tail)) := by simp [span]
  have lo : w.lo ∈ w.data.lane b := by simp [seq]
  have hi : w.hi ∈ w.data.lane b := by simp [seq]
  obtain ⟨_,left,west⟩ := walked surf inj lo rfl a.west rfl a.westWalk
  obtain ⟨_,right,east⟩ := walked surf inj hi rfl a.east rfl a.eastWalk
  refine ⟨left (by decide),right (by decide),?_⟩
  let L := crossed (w.data.lane b) τ false w.lo a.left
  let R := crossed (w.data.lane b) τ true w.hi a.right
  let C := w.lo :: (w.vs ++ [w.hi])
  have sub : (columns (w.data.lane b) τ a.left a.right).toFinset ⊆ (L ∪ R) ∪ C.toFinset := by
    intro v m
    obtain ⟨mv,cl,l,r⟩ := mem_columns.mp (List.mem_toFinset.mp m)
    have ord := increasing lane
    rw [seq] at ord
    simp only [Finset.mem_union,List.mem_toFinset]
    have orig := mv
    rw [seq] at mv
    rcases List.mem_append.mp mv with mp|ms
    · have lt := (List.pairwise_append.mp ord).2.2 v mp _ List.mem_cons_self
      exact .inl (.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr orig,cl,
        neg_lt_neg lt,neg_le_neg l⟩))
    rcases List.mem_cons.mp ms with rfl|ms
    · exact .inr List.mem_cons_self
    rcases List.mem_append.mp ms with ms|ms
    · exact .inr (List.mem_cons_of_mem _ (List.mem_append_left _ ms))
    rcases List.mem_cons.mp ms with rfl|ms
    · exact .inr (by simp [C])
    have rest := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).2
    have lt := (List.pairwise_cons.mp (List.pairwise_append.mp rest).2.1).1 v ms
    exact .inl (.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr orig,cl,lt,r⟩))
  have nd : (columns (w.data.lane b) τ a.left a.right).Nodup :=
    ((corridor surf inj a.left a.right).path.1).of_map _
  rw [←List.toFinset_card_of_nodup nd]
  have len : C.length = xs.length + 2 := by simp [C,w.patch_length]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (le_trans (Nat.add_le_add ((Finset.card_union_le ..).trans (Nat.add_le_add west east))
      (List.toFinset_card_le C)) (by omega)))

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
