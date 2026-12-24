module

public import DCH.Hull.ChartSlotGroveRank
import Mathlib.Tactic

/-! Every point has a resident coordinate record, including points hidden strictly below the block root. -/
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


open Lift
open JoinDelete.Physical.JoinFork (extends_mem)

theorem Family.base (tree : Family hs ranks ∅ d H l node X)
    {p : Point} (member : p∈l.lines) : d.base p∈H.keys := by
  induction tree with
  | tip live mem _ =>
    have one := Finset.card_eq_one.mp (Nat.le_antisymm mem.small
      (Finset.card_pos.mpr ⟨p,member⟩))
    obtain ⟨x,hx⟩ := one
    exact old_base (live.rootAt rfl)
      (by rw [hx] at member;rw [hx,BlockState.singleton_chain];simpa using member)
  | branch points _ _ fork _ _ apart _ _ ih₁ ih₂ =>
    rw [points] at member
    exact extends_mem fork.extends_ ((Finset.mem_union.mp member).elim ih₁ ih₂)

theorem Rooted.fixed {g : Names} (old : Rooted hs ranks d H w l)
    (more : Extends H J) (same : ∀i∈H.keys,g i=i) :
    Rooted hs ranks (directory g d) J w l := by
  apply (old.more more).change
  obtain ⟨_,_,_,_,tree⟩ := old
  exact fun _ hp => same _ (tree.base hp)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
