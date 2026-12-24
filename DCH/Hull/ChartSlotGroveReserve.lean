module

public import DCH.Hull.ChartSlotGroveLoop
import Mathlib.Tactic

/-! Extend every child frame by the finite set of fresh scheduler addresses, then discharge the reservation after the queue finishes. -/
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


open Lift (trim trim_keys trim_lookup)
open JoinDelete.Physical.JoinFork (extends_mem)

def behind (H K : Rows 9) (pool : Finset ℕ) := trim K (H.keys ∪ pool)

theorem behind_ext (H K) (pool) : Extends (behind H K pool) K := by
  intro i r rd
  rw [behind,trim_lookup] at rd
  split at rd
  · exact rd
  · cases rd

theorem within (more : Extends H K) (pool) : Extends H (behind H K pool) := by
  intro i r rd
  rw [behind,trim_lookup,ite_eq_left (Finset.mem_union_left _
    (show i∈H.keys from Finmap.mem_of_lookup_eq_some rd))]
  exact more _ _ rd

noncomputable def augment (pair : Wire.Mounted H J d S T A B i j child leaf root)
    (more : Extends J K) (away : Disjoint pool J.keys) :
    Wire.Mounted (behind H K pool) K d S T A B i j child leaf root := by
  let p := expand pair more
  refine ⟨pair.before,pair.after_,pair.issued,behind_ext H K pool,?_,p.read,p.coords⟩
  intro a hi h
  rw [behind,trim_keys] at h
  exact (Finset.mem_union.mp (Finset.mem_inter.mp h).2).elim (pair.fresh_ _ hi)
    (fun hit => Finset.disjoint_left.mp away hit (pair.owned_live _ hi))

theorem Family.pad (tree : Family hs ranks ∅ d J l node X)
    (more : Extends J K) (away : Disjoint pool J.keys) (hold : pool⊆K.keys) :
    Family hs ranks pool d K l node X := by
  induction tree generalizing K with
  | tip live mem _ =>
    refine .tip (live.extend more) ?_ hold
    exact ⟨mem.unit,mem.small,fun x hx => Merger.Physical.SourceSplice.Extends.read more (mem.bottom x hx),
      mem.away,mem.detached,fun _ hi => extends_mem more (mem.controller hi),Disjoint.mono_left mem.controller away.symm⟩
  | @branch H J _ _ _ _ _ _ _ _ _ _ points size balanced fork _ _ dis live index ih₁ ih₂ =>
    have less := within (fork.extends_.trans more) pool
    have free : Disjoint pool H.keys :=
      Disjoint.mono_right (fun _ hi => extends_mem fork.extends_ hi) away
    have fit : pool⊆(behind H K pool).keys := by
      rw [behind,trim_keys];exact Finset.subset_inter hold Finset.subset_union_right
    exact .branch points size balanced (augment fork more away) (ih₁ less free fit)
      (ih₂ less free fit) dis (live.extend more) index

theorem Family.forget (tree : Family hs ranks pool d J l node X) :
    Family hs ranks ∅ d J l node X := by
  induction tree with
  | tip live mem _ => exact .tip live ⟨mem.unit,mem.small,mem.bottom,mem.away,mem.detached,mem.controller,by simp⟩ (Finset.empty_subset _)
  | branch points size balanced fork _ _ dis live index a b => exact .branch points size balanced fork a b dis live index

def Rooted (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ) (d : JoinDelete.Physical.Directory)
    (H : Rows 9) (w : Word) (l : Block rep) :=
  Present l ∧ ∃i A,w=.ptr i ∧ Family hs ranks ∅ d H l i A

theorem Rooted.more (old : Rooted hs ranks d H w l) (more : Extends H K) : Rooted hs ranks d K w l := by
  obtain ⟨live,i,A,ptr,tree⟩ := old
  exact ⟨live,i,A,ptr,tree.extend more⟩

theorem Rooted.visible (old : Rooted hs ranks d H w l) :
    Present l ∧ Nonempty (Root d H l.lines w) := by
  obtain ⟨live,i,A,ptr,tree⟩ := old
  exact ⟨live,⟨tree.current.rootAt ptr⟩⟩


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
