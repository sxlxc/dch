module

public import DCH.Hull.ChartSlotGroveReserve
public import DCH.Hull.ChartSlotDelayed
import Mathlib.Tactic

/-! A child subheap sees the same scratch list and keeps all its merger rows after the queue is reclaimed. -/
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


open Arena (clearedRows clearedRows_lookup)
variable {ids : List ℕ}

theorem old_spine (old : Arena.SpineAt (F:=7) 0 J ids)
    (more : Extends H J) (hold : ids.toFinset⊆H.keys) :
    Arena.SpineAt (F:=7) 0 H ids := by
  induction ids with
  | nil => trivial
  | cons i ids ih =>
    obtain ⟨⟨v,rd,next⟩,tail⟩ := old
    obtain ⟨u,hit⟩ := Finmap.mem_iff.mp (hold (List.mem_toFinset.mpr List.mem_cons_self))
    have eq := Option.some.inj ((more _ _ hit).symm.trans rd)
    subst v
    exact ⟨⟨u,hit,next⟩,ih tail (fun _ hi =>
      hold (List.mem_toFinset.mpr (.tail _ (List.mem_toFinset.mp hi))))⟩

theorem old_scratch (old : Scratch J ids) (more : Extends H J)
    (hold : ids.toFinset⊆H.keys) : Scratch H ids :=
  ⟨old_spine old.chain more hold,fun _ hi _ rd => old.plain _ hi _ (more _ _ rd)⟩

theorem clear_more (more : Extends H J) :
    Extends (clearedRows H ids) (clearedRows J ids) := by
  intro i v rd
  rw [clearedRows_lookup] at rd ⊢
  split at rd
  · cases rd
  · rename_i miss;rw [ite_eq_right miss];exact more _ _ rd

noncomputable def clearPair (pair : Wire.Mounted H J d S T A B i j child leaf root)
    (old : Scratch J ids) (hold : ids.toFinset⊆H.keys) :
    Wire.Mounted (clearedRows H ids) (clearedRows J ids) d S T A B i j child leaf root := by
  refine ⟨pair.before,pair.after_,pair.issued,clear_more pair.extends_,?_,?_,?_⟩
  · intro a hi hit
    rw [Arena.clearedRows_keys] at hit
    exact pair.fresh_ _ hi (Finset.mem_sdiff.mp hit).1
  · intro a hi
    have free : a∉ids := fun h => pair.fresh_ _ hi (hold (List.mem_toFinset.mpr h))
    rw [clearedRows_lookup,ite_eq_right free];exact pair.read _ hi
  · intro a x y left right
    obtain ⟨u,v⟩ := pair.coords _ _ _ left right
    have off : a∉ids := by
      obtain ⟨w,rd,val⟩ := Option.map_eq_some_iff.mp u
      intro bad
      rcases inside old.chain bad rd with nil_|⟨z,_,ptr⟩
      · rw [val] at nil_;contradiction
      · rw [val] at ptr;contradiction
    refine ⟨old.vertical.point _ _ u,?_⟩
    simp only [Wire.word,FingerTree.Code.read,clearedRows_lookup,ite_eq_right off]
    exact v


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
