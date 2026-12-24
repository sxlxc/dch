module

public import DCH.Hull.ChartSlotGrovePostponed
import Mathlib.Tactic

/-! A hidden deletion retains the identical family, including its stored internal children and shell addresses. Only the selected block acquires another tombstone. -/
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

variable {past : Archived rep j}
  {i : Route (epochHeight j)} {node : ℕ} {X : List Merger.Physical.Cell}

theorem Postponed.clean (ok : Postponed v past) (hi : i∈v.data.frame.epoch.head.ranks.flatten) :
    ∀q∈UpperChain (past i).lines,q∉tombstones v past i := by
  rw [←ok.hull _ hi]
  exact fun _ h h' => (Finset.mem_sdiff.mp h').2 (Lift.Owner.member (r:=i) h)

theorem Postponed.mark (ok : Postponed v past) (p : Point) (big live)
    (hi : i∈v.data.frame.epoch.head.ranks.flatten) :
    let b := (v.erase p big live).ret
    tombstones b past i = if i=Slot.target v p live then Insert.insert p (tombstones v past i)
      else tombstones v past i := by
  unfold tombstones
  dsimp only
  rw [erased_live]
  have same : p∈(past i).lines ↔ i=Slot.target v p live := by
    refine ⟨?_,by rintro rfl;exact ok.current live⟩
    exact fun hp => by
      by_contra ne
      exact Finset.disjoint_left.mp (ok.apart i hi _ (Slot.target_active v p live) ne) hp (ok.current live)
  ext q
  split <;> simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert] <;> grind

theorem Postponed.tally (ok : Postponed v past) (p : Point) (big live) :
    let b := (v.erase p big live).ret
    let u := Slot.target v p live
    (tombstones b past u).card=(tombstones v past u).card+1 := by
  dsimp only
  rw [ok.mark p big live (Slot.target_active v p live),ite_eq_left rfl]
  exact Finset.card_insert_of_notMem (fun h => (Finset.mem_sdiff.mp h).2 live)

def ArchivedForest (v : Tagged hs hp j) (past : Archived rep j) (dir : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (m : Rows 6) (H : Rows 9) :=
  Postponed v past ∧ ∀i∈v.data.frame.epoch.head.ranks.flatten,
    Rooted hs m.keys dir H (content m db i).block (past i)

def Deferred (v : Tagged hs hp j) (dir : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (m : Rows 6) (H : Rows 9) :=
  ∃past,ArchivedForest v past dir db m H

theorem Cover.defer (before : Cover v dir db m H) : Deferred v dir db m H :=
  ⟨original v,Postponed.start v,before⟩

theorem ArchivedForest.hidden (before : ArchivedForest v past dir db m H) (p : Point) (big live)
    (miss : ¬Visible v p live) : ArchivedForest (v.erase p big live).ret past dir db m H := by
  refine ⟨before.1.erase p big live miss,?_⟩
  rw [(erase_order v p big live).1]
  exact before.2

theorem Deferred.hidden (prior : Deferred v dir db m H) (p : Point) (big live)
    (miss : ¬Visible v p live) : Deferred (v.erase p big live).ret dir db m H :=
  let ⟨past,stored⟩ := prior
  ⟨past,stored.hidden p big live miss⟩

theorem ArchivedForest.read (old : ArchivedForest v past dir db m H)
    (hi : i∈v.data.frame.epoch.head.ranks.flatten) :
    ∃node X, (content m db i).block=.ptr node ∧ Family hs m.keys ∅ dir H (past i) node X ∧
      At dir H (v.data.frame.epoch.head.blocks.get i).lines node X ∧
      ∀x∈X,x.point∈v.data.live := by
  obtain ⟨_,node,X,ptr,tree⟩ := old.2 _ hi
  have root := tree.current
  have points := root.hull.points.trans (old.1.hull i hi).symm
  refine ⟨node,X,ptr,tree,⟨root.thread,
    ⟨root.hull.chain,points,root.hull.handles⟩,root.count,root.vertical⟩,?_⟩
  intro x hx
  apply Lift.Owner.member (r:=i)
  rw [←points]
  exact List.mem_map_of_mem hx

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
