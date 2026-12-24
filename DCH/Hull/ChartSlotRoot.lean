module

public import DCH.Hull.ChartSlotVertical
import Mathlib.Tactic

/-! A block root is one word. It points to the counted header and
both endpoints of its upper chain. The predicate below exposes the
same thread and directory that the native group join consumes. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends Cell)
open Merger.Physical.SourceSplice (Thread)
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C}
  {m k : Rows 6} {H K : Rows 9} {mate next : ℕ → ℕ} {p : Point}
  {root base occ : ℕ} {d e : JoinDelete.Physical.Directory} {S : Finset Point} {w : Word}

structure Root (d : JoinDelete.Physical.Directory) (H : Rows 9) (S : Finset Point) (w : Word) where
  node : ℕ
  cells : List Cell
  handle : w=.ptr node
  thread : Thread H node cells
  hull : JoinVisibility.HullList d H S cells
  count : FingerTree.Code.read H node 2=some (.scalar cells.length)
  vertical : Paths H node cells

def Linked (m : Rows 6) (b : Kinetic.BlockState.Store rep) (w : Word) : Prop :=
  ∃H mate d,Packed H m mate ∧ Nonempty (Root d H b.lines w)

def Root.move (q : Root d H S w) (ext : Extends H K)
    (bases : ∀p∈S,e.base p=d.base p) : Root e K S w where
  node := q.node
  cells := q.cells
  handle := q.handle
  thread := q.thread.extend ext
  count := Merger.Physical.SourceSplice.Extends.read ext q.count
  vertical := (Above.extend ext).paths q.vertical
  hull := by
    refine ⟨ext.chain q.hull.chain,q.hull.points,?_⟩
    intro c hc
    have mem : c.point∈UpperChain S := q.hull.points ▸ List.mem_map_of_mem hc
    exact (q.hull.handles c hc).trans
      (bases c.point (upperVertices_subset _ (mem_upperChain.mp mem))).symm

def withLeaf (d : JoinDelete.Physical.Directory) (p : Point) (root base occ : ℕ) : JoinDelete.Physical.Directory :=
  ⟨Function.update d.base p base,Function.update d.leaf p root,
    Function.update d.top p (some occ)⟩

def Grown.retain (growth : Grown H K mate next m k) (q : Root d H S w)
    (fresh : p∉S) (root base occ : ℕ) :
    Root (withLeaf d p root base occ) K S w :=
  q.move growth.extends_ (fun z mem => Function.update_of_ne (fun eq : z=p => fresh (eq ▸ mem)) ..)

def rootOf (hs : Merger.Spec ops rep φ C) (ready : Singleton.Ready H root base occ p)
    (base_ : d.base p=base) :
    Root d H (((Kinetic.BlockState.primary hs).singleton p).ret.lines) (.ptr root) where
  node := root
  cells := [⟨occ,base,p⟩]
  handle := rfl
  thread := ready.thread
  hull := by
    refine ⟨ready.thread.cells,?_,?_⟩
    · rw [show (((Kinetic.BlockState.primary hs).singleton p).ret.lines)={p} from
        (Kinetic.BlockState.primary hs).leaf_set p,Kinetic.BlockState.singleton_chain]
      rfl
    · intro c hc;obtain rfl := List.mem_singleton.mp hc;exact base_.symm
  count := by simpa using ready.count
  vertical := singleton_vertical ready

def Root.grown (hs : Merger.Spec ops rep φ C) (d : JoinDelete.Physical.Directory)
    (ready : Singleton.Ready H root base occ p) :
    Root (withLeaf d p root base occ) H
      (((Kinetic.BlockState.primary hs).singleton p).ret.lines) (.ptr root) :=
  rootOf hs ready (Function.update_self ..)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
