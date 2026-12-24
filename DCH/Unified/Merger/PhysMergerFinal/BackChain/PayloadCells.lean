module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.PayloadReads
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine HeapFrame
open TieBookWrapper (Heap)
open SymbolicCreate
open scoped Classical

private theorem agree_union (a : Heap) {f g : Heap} {xs : Finset ℕ}
    (keep : Agrees f g xs) : Agrees (a ∪ f) (a ∪ g) xs := by
  intro i m
  by_cases h : i ∈ a
  · rw [Finmap.lookup_union_left h,Finmap.lookup_union_left h]
  · rw [Finmap.lookup_union_right h,Finmap.lookup_union_right h,keep i m]

theorem points_footprint {a f : Heap} {vs : List PerturbCmp.TaggedPoint} {ids : List ℕ}
    (cells : PtCells f (a ∪ f) vs ids) :
    ∃ xs : Finset ℕ, ∀ g, Agrees f g xs → PtCells g (a ∪ g) vs ids := by
  induction vs generalizing ids with
  | nil => cases ids <;> exact ⟨∅,fun _ _ => cells⟩
  | cons v vs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨row,addr,lk,tag,ptr,next,pt⟩,more⟩ := cells
      obtain ⟨xs,go⟩ := ih more
      refine ⟨insert i (insert addr xs),fun g keep => ⟨⟨row,addr,?_,tag,ptr,next,?_⟩,go g (keep.mono ?_)⟩⟩
      · exact (agree_union a keep i (by simp)).trans lk
      · exact point_frame pt (keep _ (by simp))
      · exact fun _ m => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem m)

theorem guards_footprint {a f : Heap} {gs : List SymCutGuard} {ids : List ℕ}
    (cells : GuardCells f (a ∪ f) gs ids) :
    ∃ xs : Finset ℕ, ∀ h, Agrees f h xs → GuardCells h (a ∪ h) gs ids := by
  induction gs generalizing ids with
  | nil => cases ids <;> exact ⟨∅,fun _ _ => cells⟩
  | cons g gs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨row,k,l,r,lk,cut,lo,hi,next,tag,x,y⟩,more⟩ := cells
      obtain ⟨xs,go⟩ := ih more
      refine ⟨insert i (shortcutRows f k ∪ coordinateRows f l g.lo ∪ coordinateRows f r g.hi ∪ xs),
        fun h keep => ⟨⟨row,k,l,r,(agree_union a keep i (by simp)).trans lk,cut,lo,hi,next,
          shortcut_frame tag (keep.mono ?_),coordinate_frame x (keep.mono ?_),
          coordinate_frame y (keep.mono ?_)⟩,go h (keep.mono ?_)⟩⟩
      all_goals exact fun _ m => Finset.mem_insert_of_mem (by aesop)

theorem gaps_footprint {a f : Heap} {gs : List SymGap} {ids : List ℕ}
    (cells : GapCells f (a ∪ f) gs ids) :
    ∃ xs : Finset ℕ, ∀ h, Agrees f h xs → GapCells h (a ∪ h) gs ids := by
  induction gs generalizing ids with
  | nil => cases ids <;> exact ⟨∅,fun _ _ => cells⟩
  | cons g gs ih =>
    cases ids with
    | nil => contradiction
    | cons i ids =>
      obtain ⟨⟨row,l,r,lk,lo,hi,next,x,y⟩,more⟩ := cells
      obtain ⟨xs,go⟩ := ih more
      refine ⟨insert i (coordinateRows f l g.lo ∪ coordinateRows f r g.hi ∪ xs),
        fun h keep => ⟨⟨row,l,r,(agree_union a keep i (by simp)).trans lk,lo,hi,next,
          coordinate_frame x (keep.mono ?_),coordinate_frame y (keep.mono ?_)⟩,go h (keep.mono ?_)⟩⟩
      all_goals exact fun _ m => Finset.mem_insert_of_mem (by aesop)

end DCH.Unified.Merger.PhysMergerFinal.BackChain
