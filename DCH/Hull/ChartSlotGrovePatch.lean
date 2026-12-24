module

public import DCH.Hull.ChartSlotGroveKeep
import Mathlib.Tactic

/-! Committing the queue output preserves every nested pair. Each old child frame receives the same write at its reserved queue address. -/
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


noncomputable def publish (pair : Wire.Mounted H J d S T A B i j child leaf root)
    (old : H.lookup k=some v) (w : Word) :
    Wire.Mounted (patch H k v w) (patch J k v w) d S T A B i j child leaf root := by
  refine ⟨pair.before,pair.after_,pair.issued,patch_more pair.extends_,?_,?_,?_⟩
  · rw [patch_keys old];exact pair.fresh_
  · intro a hit
    have ne : a≠k := fun eq => pair.fresh_ _ hit (eq.symm ▸ Finmap.mem_of_lookup_eq_some old)
    exact (Finmap.lookup_insert_of_ne _ ne).trans (pair.read _ hit)
  · intro a x y left right
    obtain ⟨u,v⟩ := pair.coords _ _ _ left right
    have rd := pair.extends_ _ _ old
    exact ⟨(patch_read rd _ _ (by decide)).trans u,(patch_read rd _ _ (by decide)).trans v⟩

theorem Family.write (tree : Family hs ranks pool d J l node X)
    (part : k∈pool) (hit : J.lookup k=some v) (safe : ScratchWrite J k) :
    Family hs ranks pool d (patch J k v w) l node X := by
  induction tree with
  | tip live mem held =>
    refine .tip (live.write hit safe) ?_ (by rw [patch_keys hit];exact held)
    exact ⟨mem.unit,mem.small,fun x hx => (patch_read hit _ _ (by decide)).trans (mem.bottom x hx),
      mem.away,mem.detached,by rw [patch_keys hit];exact mem.controller,mem.reserve⟩
  | branch points size balanced fork left right apart live index ih₁ ih₂ =>
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (left.reserve part)
    have eq := Option.some.inj ((fork.extends_ _ _ rd).symm.trans hit)
    subst row
    have prior := narrow fork.extends_ safe
    exact .branch points size balanced (publish fork rd w) (ih₁ rd prior) (ih₂ rd prior) apart (live.write hit safe) index

theorem Family.combine (left : Family hs ranks pool d H l i A)
    (right : Family hs ranks pool d H r j B) (apart : Disjoint l.lines r.lines)
    (made : Wire.Mounted H J d l.lines r.lines A B i j child leaf root)
    (index : Prepare.Operand.Index.Indexed made) (balanced : l.weight=r.weight) :
    Family hs ranks pool d J ((BlockState.primary hs).join l r).ret root made.fork.upper := by
  have lc := left.current
  have rc := right.current
  exact .pair made left right apart
    ⟨made.parent.level,⟨made.parent.level.cells,made.fork.upperHull.points,made.fork.upperHull.handles⟩,
      by simp [FingerTree.Code.read,made.parent.data,JoinDelete.Physical.JoinLevel.header],
      Prepare.Operand.Index.paths made lc.hull rc.hull lc.vertical rc.vertical⟩ index balanced


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
