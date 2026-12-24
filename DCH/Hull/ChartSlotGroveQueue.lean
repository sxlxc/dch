module

public import DCH.Hull.ChartSlotGrovePatch
import Mathlib.Tactic

/-! Every active queue row owns a represented tree, including both merger caches of each of its internal nodes. -/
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


variable {x y z : Group.Cell} {xs ys zs : List Group.Cell} {a b n : ℕ} {s t : Work}

def Current (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (pool : Finset ℕ) (d : JoinDelete.Physical.Directory) (H : Rows 9)
    (x : Group.Cell) (l : Block rep) : Prop :=
  ∃v i A,H.lookup x.addr=some v ∧ v 3=.ptr i ∧ Family hs ranks pool d H l i A

def Queue (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (pool : Finset ℕ) (d : JoinDelete.Physical.Directory) (H : Rows 9)
    (xs : List Group.Cell) (bs : List (Block rep)) : Prop :=
  List.Forall₂ (Current hs ranks pool d H) xs bs

theorem pending_live (old : Tape H b zs) : (zs.map Group.Cell.addr).toFinset⊆H.keys := by
  intro i hi
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
  induction zs with
  | nil => cases hu
  | cons z zs ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · obtain ⟨_,rd,_⟩ := old.1;exact Finmap.mem_of_lookup_eq_some rd
    · exact ih old.2 h (List.mem_toFinset.mpr (List.mem_map_of_mem h))

theorem Queue.advance (queue : Queue hs ranks pool d H xs bs)
    (more : Extends H J) (part : k∈pool) (hit : J.lookup k=some v)
    (away : k∉xs.map Group.Cell.addr) (safe : ScratchWrite J k) :
    Queue hs ranks pool d (patch J k v w) xs bs := by
  induction queue with
  | nil => exact .nil
  | cons u _ ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at away
    obtain ⟨r,i,A,rd,addr,tree⟩ := u
    exact .cons ⟨r,i,A,(Finmap.lookup_insert_of_ne _ (Ne.symm away.1)).trans
      (more _ _ rd),addr,(tree.extend more).write part hit safe⟩ (ih away.2)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
