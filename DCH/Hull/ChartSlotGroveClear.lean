module

public import DCH.Hull.ChartSlotGroveTrim
public import DCH.Hull.ChartSlotGrovePerform
import Mathlib.Tactic

/-! Recursive ownership survives queue reclamation down to the original singleton leaves. -/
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

theorem At.clear (live : At d H S i X) (scratch : Scratch H ids) :
    At d (clearedRows H ids) S i X :=
  at_root (afterRelease scratch (live.rootAt rfl))

theorem Family.clear (tree : Family hs ranks ids.toFinset d H l i X)
    (scratch : Scratch H ids) : Family hs ranks ∅ d (clearedRows H ids) l i X := by
  induction tree with
  | tip live mem _ =>
    refine .tip (live.clear scratch) ?_ (Finset.empty_subset _)
    obtain ⟨_,safe⟩ := scratch.chain_keep live.thread.cells
    refine ⟨mem.unit,mem.small,?_,mem.away,mem.detached,?_,by simp⟩
    · intro x hx
      rw [FingerTree.Code.read,clearedRows_lookup,
        ite_eq_right (safe _ (List.mem_map_of_mem hx))]
      exact mem.bottom _ hx
    · rw [Arena.clearedRows_keys]
      exact fun _ hi => Finset.mem_sdiff.mpr ⟨mem.controller hi,Finset.disjoint_left.mp mem.reserve hi⟩
  | branch points size balanced fork left _ apart live index ih₁ ih₂ =>
    have prior := old_scratch scratch fork.extends_ left.reserve
    exact .branch points size balanced (clearPair fork scratch left.reserve) (ih₁ prior) (ih₂ prior)
      apart (live.clear scratch) index


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
