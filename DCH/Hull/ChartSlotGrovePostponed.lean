module

public import DCH.Hull.ChartSlotGroveIndexDisjoint
public import DCH.Hull.ChartSlotGroveCover
public import DCH.Hull.ChartSlotPublishRebase
import Mathlib.Tactic

/-! Postponement at the primary roots, following topdown.tex 1092–1095. The physical trees retain their old input sets. Only the live projection loses a hidden line. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer Catalog
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j h : ℕ} {m k : Rows 6} {ids : List ℕ} {d : Table (epochHeight j)}
  {stack count : Word}

open Epoch.Group
open Lift (Visible erased_target target_member erased_live hidden_chain)
open Lift.Owner (chain)
variable {v : Tagged hs hp j} {db : Slot.Table (epochHeight j)} {p : Point}
  {dir : JoinDelete.Physical.Directory} {H : Rows 9}

/-- An archive is a proof witness for the block roots still on the heap.
The subtraction from these point sets specifies the pending tombstones. -/
abbrev Archived (rep : σ → Merger.Inputs → Merger.LocatorTable → Prop) (j : ℕ) :=
  Route (epochHeight j) → Block rep

def original (v : Tagged hs hp j) : Archived rep j :=
  v.data.frame.epoch.head.blocks.get

structure Postponed (v : Tagged hs hp j) (past : Archived rep j) : Prop where
  apart : ∀i∈v.data.frame.epoch.head.ranks.flatten,∀k∈v.data.frame.epoch.head.ranks.flatten,
    i≠k → Disjoint (past i).lines (past k).lines
  live : ∀i∈v.data.frame.epoch.head.ranks.flatten,
    (v.data.frame.epoch.head.blocks.get i).lines=(past i).lines ∩ v.data.live
  mass : ∀i∈v.data.frame.epoch.head.ranks.flatten,
    (v.data.frame.epoch.head.blocks.get i).weight=(past i).weight
  hull : ∀i∈v.data.frame.epoch.head.ranks.flatten,
    chain v i=UpperChain (past i).lines
  known : ∀i∈v.data.frame.epoch.head.ranks.flatten,∀q∈(past i).lines,q∈v.book.domain

variable {past : Archived rep j}

theorem Postponed.start (v : Tagged hs hp j) : Postponed v (original v) := by
  refine ⟨?_,?_,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  · let f := v.data.frame
    let separate := fun a b => Disjoint (f.epoch.head.blocks.get a).lines (f.epoch.head.blocks.get b).lines
    have : Std.Symm separate := ⟨fun _ _ h => Disjoint.symm h⟩
    have pair : f.epoch.head.ranks.flatten.Pairwise separate := by
      have rel := f.epoch.valid.1.apart
      rw [flatten_rank] at rel
      exact (List.pairwise_map (f := f.epoch.shadow.layer.blocks.get)
        (R := fun a b => Disjoint a.lines b.lines)).mp rel
    exact fun _ hi _ hk ne => pair.forall hi hk ne
  · intro i _
    exact (Finset.inter_eq_left.mpr (Lifted.slot_subset v.data.frame i)).symm
  exact fun i _ _ hi => Lift.live_tickets v _ (Lifted.slot_subset v.data.frame i hi)

def tombstones (v : Tagged hs hp j) (past : Archived rep j) (i : Route (epochHeight j)) :=
  (past i).lines \ v.data.live

theorem Postponed.current (ok : Postponed v past) (live : p∈v.data.live) :
    p∈(past (Slot.target v p live)).lines := by
  have mem := target_member v p live
  rw [ok.live _ (Slot.target_active v p live)] at mem
  exact (Finset.mem_inter.mp mem).1

theorem Postponed.erase (ok : Postponed v past) (p : Point) (big live)
    (miss : ¬ Visible v p live) : Postponed (v.erase p big live).ret past := by
  obtain ⟨ranks,_,others⟩ := erase_order v p big live
  constructor
  · rw [ranks];exact ok.apart
  · intro i hi
    rw [ranks] at hi
    rw [erased_live]
    by_cases eq : i=Slot.target v p live
    · subst i
      rw [erased_target]
      refine ((BlockState.primary hs).erase_set _ _ (target_member v p live)).trans ?_
      change (v.data.frame.epoch.head.blocks.get _).lines.erase p=_
      rw [ok.live _ hi]
      ext q; simp [and_left_comm]
    rw [others _ eq,ok.live _ hi]
    have off : p∉(past i).lines := fun hp =>
      Finset.disjoint_left.mp (ok.apart i hi _ (Slot.target_active v p live) eq) hp (ok.current live)
    ext q
    simp only [Finset.mem_inter,Finset.mem_erase]
    grind
  · intro i hi
    rw [ranks] at hi
    by_cases eq : i=Slot.target v p live
    · subst i;rw [erased_target]
      exact (BlockState.eraseCall hs _ _).property.weight.trans (ok.mass _ hi)
    rw [others _ eq];exact ok.mass _ hi
  · intro i hi
    rw [ranks] at hi
    by_cases eq : i=Slot.target v p live
    · subst i;exact (hidden_chain v p big live miss).trans (ok.hull _ hi)
    unfold chain
    rw [others _ eq];exact ok.hull _ hi
  · rw [ranks];exact ok.known

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
