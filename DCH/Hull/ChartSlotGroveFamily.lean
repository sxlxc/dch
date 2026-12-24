module

public import DCH.Hull.ChartSlotWireMountedRank
public import DCH.Hull.ChartGroupNativePerform
import Mathlib.Tactic

/-! Retain the recursive decomposition of the physical Join queue alongside the root word. -/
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


/-- The live, counted root at a given address with these occurrence rows. -/
structure At (d : JoinDelete.Physical.Directory) (H : Rows 9) (S : Finset Point)
    (node : ℕ) (xs : List Merger.Physical.Cell) : Prop where
  thread : Thread H node xs
  hull : JoinDelete.Physical.JoinVisibility.HullList d H S xs
  count : FingerTree.Code.read H node 2=some (.scalar xs.length)
  vertical : Paths H node xs

def At.rootAt (src : At d H S node X) (ptr : w=.ptr node) : Root d H S w :=
  ⟨node,X,ptr,src.thread,src.hull,src.count,src.vertical⟩

theorem at_root (old : Root d H S w) : At d H S old.node old.cells :=
  ⟨old.thread,old.hull,old.count,old.vertical⟩

/-- A terminal is a singleton or its retired empty leaf. We retain the
rank-controller addresses in every child frame so that the next schedule
can update the ranks without disturbing a private cache. -/
structure Boundary (ranks pool : Finset ℕ) (l : Block rep) (H : Rows 9) (node : ℕ)
    (A : List Merger.Physical.Cell) : Prop where
  unit : l.weight=1
  small : l.lines.card≤1
  bottom : ∀x∈A,FingerTree.Code.read H x.addr 5=some .nil
  away : node∉ranks
  detached : ∀x∈A,x.addr∉ranks
  controller : ranks⊆H.keys
  reserve : Disjoint ranks pool

/-- The scheduled Join calls at this level. Every internal node owns two
mergers, both input forests and their downward links. The pool names only
queue addresses, never a merger row. -/
inductive Family (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (pool : Finset ℕ) (d : JoinDelete.Physical.Directory) :
    Rows 9 → Block rep → ℕ → List Merger.Physical.Cell → Prop
  | tip {H : Rows 9} {l : Block rep} {i : ℕ} {A : List Merger.Physical.Cell} (live : At d H l.lines i A) (mem : Boundary ranks pool l H i A) (space : pool⊆H.keys) :
      Family hs ranks pool d H l i A
  | branch {H J : Rows 9} {l r : Block rep} {i j : ℕ} {A B : List Merger.Physical.Cell} {child leaf root : ℕ}
      {out : Block rep} (points : out.lines=l.lines∪r.lines) (size : out.weight=l.weight+r.weight)
      (balanced : l.weight=r.weight)
      (fork : Wire.Mounted H J d l.lines r.lines A B i j child leaf root)
      (left : Family hs ranks pool d H l i A)
      (right : Family hs ranks pool d H r j B)
      (apart : Disjoint l.lines r.lines)
      (live : At d J (l.lines∪r.lines) root fork.fork.upper)
      (index : Prepare.Operand.Index.Indexed fork) :
      Family hs ranks pool d J out root fork.fork.upper

/-- Fresh creation is one instance of the internal-node rule. A later
replacement keeps historical merger state and preserves both observations. -/
theorem Family.pair {H J : Rows 9} {l r : Block rep} {i j : ℕ} {A B : List Merger.Physical.Cell} {child leaf root : ℕ}
      (fork : Wire.Mounted H J d l.lines r.lines A B i j child leaf root)
      (left : Family hs ranks pool d H l i A)
      (right : Family hs ranks pool d H r j B)
      (apart : Disjoint l.lines r.lines)
      (live : At d J (l.lines∪r.lines) root fork.fork.upper)
      (index : Prepare.Operand.Index.Indexed fork) (balanced : l.weight=r.weight) :
      Family hs ranks pool d J ((BlockState.primary hs).join l r).ret root fork.fork.upper :=
  .branch ((BlockState.primary hs).join_set _ _ apart)
    ((BlockState.primary hs).join_weight _ _) balanced fork left right apart live index

theorem Family.current (old : Family hs ranks pool d H l node X) : At d H l.lines node X := by
  cases old with
  | tip live _ _ => exact live
  | branch points _ _ _ _ _ _ live _ => rw [points];exact live

theorem Family.controller (old : Family hs ranks pool d H l node X) : ranks⊆H.keys := by
  induction old with
  | tip _ leaf _ => exact leaf.controller
  | branch _ _ _ fork _ _ _ _ _ ih _ =>
    intro i hi;exact JoinDelete.Physical.JoinFork.extends_mem fork.extends_ (ih hi)

theorem Family.reserve (old : Family hs ranks pool d H l node X) : pool⊆H.keys := by
  induction old with
  | tip _ _ held => exact held
  | branch _ _ _ fork _ _ _ _ _ ih _ =>
    intro i hi;exact JoinDelete.Physical.JoinFork.extends_mem fork.extends_ (ih hi)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
