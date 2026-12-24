module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Absorb
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

namespace Band
variable {d h : ℕ} {x y : Band d}

structure Regular (x : Band d) : Prop where
  nd : ∀ i, (x.level i).Nodup
  top : ∀ i j, i ≠ j → (x.level i).Disjoint (x.level j)
  base : ∀ i, (x.items.map Item.addr).Disjoint (x.level i)
  items : (x.items.map Item.addr).Nodup

theorem tree_regular (t : NTree h) (nd : (tree d t).keys.Nodup) : (tree d t).Regular :=
  ⟨level_nd nd,fun _ _ ne _ hi hj => level_ne nd ne hi hj rfl,
   fun _ _ hi hj => nodup_ne_of_mem_lr nd hi (node_mem hj) rfl,(List.nodup_append.mp nd).1⟩

theorem append_regular (nd : (x ++ y).keys.Nodup)
    (hx : x.keys.Nodup → x.Regular) (hy : y.keys.Nodup → y.Regular) : (x ++ y).Regular := by
  obtain ⟨nx,ny,sep⟩ := List.nodup_append.mp nd
  specialize hx nx
  specialize hy ny
  refine ⟨fun i => List.nodup_append.mpr ⟨hx.nd i,hy.nd i,
    fun _ hi _ hj => sep _ (x.level_mem i _ hi) _ (y.level_mem i _ hj)⟩,?_,?_,?_⟩
  · intro i j ne a hi hj
    rcases List.mem_append.mp hi with hi|hi <;> rcases List.mem_append.mp hj with hj|hj
    · exact hx.top _ _ ne hi hj
    · exact sep _ (x.level_mem i _ hi) _ (y.level_mem j _ hj) rfl
    · exact sep _ (x.level_mem j _ hj) _ (y.level_mem i _ hi) rfl
    · exact hy.top _ _ ne hi hj
  · intro i a hi hj
    rw [items_append,List.map_append] at hi
    rcases List.mem_append.mp hi with hi|hi <;> rcases List.mem_append.mp hj with hj|hj
    · exact hx.base _ hi hj
    · exact sep _ (x.items_mem _ hi) _ (y.level_mem i _ hj) rfl
    · exact sep _ (x.level_mem i _ hj) _ (y.items_mem _ hi) rfl
    · exact hy.base _ hi hj
  · rw [items_append,List.map_append]
    exact List.nodup_append.mpr ⟨hx.items,hy.items,fun _ hi _ hj => sep _ (x.items_mem _ hi) _
      (y.items_mem _ hj)⟩

theorem single_regular (m : Item) (_ : (single d m).keys.Nodup) : (single d m).Regular := by
  constructor <;> simp [single]

theorem wing_regular (w : Wing) (side : Bool) (nd : (w.band d side).keys.Nodup) :
    (w.band d side).Regular := by
  cases w with
  | empty => constructor <;> simp [Wing.band,empty]
  | full t m =>
    cases side
    · exact append_regular (x := tree d t) (y := single d m) nd (tree_regular t) (single_regular m)
    · exact append_regular (x := single d m) (y := tree d t) nd (single_regular m) (tree_regular t)

theorem regular {l r : Wing} {v : NTree h} (nd : (forest d l v r).keys.Nodup) :
    (forest d l v r).Regular :=
  append_regular nd (fun n => append_regular n (wing_regular l false) (tree_regular v)) (wing_regular r true)

end Band
