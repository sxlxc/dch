module

public import DCH.Hull.ChartSlotGroveCover
public import DCH.Hull.ChartSlotGroveSolo
public import DCH.Hull.ChartSlotOwnerPinSoloCall
public import DCH.Hull.ChartSlotOwnerPinSoloCollect
import Mathlib.Tactic

/-! Identify the physical descent through the exact cells read at a visible rank. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open JoinDelete (inputsAt)
open SingletonEdit


variable {big : 256≤j} {live : p∈v.data.live}

/-- The occurrence passed to the machine belongs to the live join tree at
the target slot. A block with another live line requires a descent. -/
structure Traced (v : Tagged hs hp j) (p : Point) (big : 256≤j) (live : p∈v.data.live)
    (db : Slot.Table (epochHeight j)) (m : Rows 6) (H : Rows 9)
    (d : JoinDelete.Physical.Directory) (s : Desk) : Prop extends Positive v p big live db m H d s where
  cover : Grove.Cover v d db m H
  trace : ∃node,∃x : Merger.Physical.Cell,∃n,s.reg 1=.ptr node ∧ s.reg 2=.ptr x.addr ∧
    x.point=p ∧ x.base=d.base p ∧ Grove.Trail hs m.keys d p H node x n (removedLines v p live) ∧
    (∃X,Grove.Family hs m.keys ∅ d H (v.data.frame.epoch.head.blocks.get (Slot.target v p live)) node X ∧ x∈X) ∧
    n<v.data.count ∧
    (1<(v.data.frame.epoch.head.blocks.get (Slot.target v p live)).lines.card → 0<n)

theorem Positive.traced (pos : Positive v p big live db m H d s)
    (cover : Grove.Cover v d db m H) : Traced v p big live db m H d s := by
  obtain ⟨q,x,pre,post,eq,pt,base,root,occ⟩ := pos.entered.cell
  obtain ⟨_,node,X,word,tree⟩ := cover _ (Slot.target_active v p live)
  have same : q.cells=X := same_root q (tree.current.rootAt word) rfl rfl
  have head := Word.ptr.inj (q.handle.symm.trans word)
  have hx : x∈X := by rw [←same,eq];simp
  obtain ⟨n,path,bound⟩ := tree.trailBound hx pt
  let f := v.data.frame
  have width := weight_le_history (BlockState.primary hs) f.epoch.shadow.layer f.epoch.valid.1 _ _
    f.epoch.valid.2.1 (Slot.target v p live)
  refine ⟨pos,cover,node,x,n,head ▸ root,occ,pt,base,path,⟨X,tree,hx⟩,bound.trans_le width,?_⟩
  intro many
  apply Nat.pos_of_ne_zero
  intro zero
  subst n
  rw [tree.line_leaf hx path.path (target_member v p live),Finset.card_singleton] at many
  exact Nat.lt_irrefl _ many

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
