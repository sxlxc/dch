module

public import DCH.Hull.ChartBucketRisePatchBindings
import Mathlib.Tactic

/-! Separating a fork from its children while descending to the changed child. The same argument works for either direction. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


open PairPage (mask mask_keep mask_lookup mask_keys)
open NavigationBuildMachine (Bounds)
open QueryPageMachine (directory)
open BTree.Addressed.DirectoryMachine (Stored)
local notation "nodes" => PageCollectMachine.items

variable {L R p : Ports} {src dst : Item α → Ports → ℕ → Prop} {A B : Finset ℕ}
  {base : Rows 4} {arg : ℕ} {e : Item α}


variable {C : Finset ℕ} {leaf : ℕ}

theorem Site.move (st : Site h n d x y i j)
    (same : ∀z∈branchArea n d x y,k.lookup z=h.lookup z) : Site k n d x y i j := by
  obtain ⟨nav,⟨_,_,desc⟩,⟨_,_,cut⟩,⟨_,num⟩,ds,ns⟩ := st
  refine ⟨(same _ ?_).trans nav,⟨_,_,(same _ ?_).trans desc⟩,
    ⟨_,_,(same _ ?_).trans cut⟩,⟨_,(same _ ?_).trans num⟩,ds,ns⟩ <;> simp [branchArea,touch]

/-- At the next descent, all untouched sibling rows survive, even
after excluding the current and pending writes. -/
theorem pass (small : Insert.insert leaf C ⊆ A) (side_ : Disjoint A B)
    (off : Disjoint (branchArea n d x y) (A ∪ B))
    (apart_ : Disjoint base.keys (branchArea n d x y ∪ (A∪B)))
    (same : ∀i∈branchArea n d x y ∪ (A∪B),i≠leaf → k.lookup i=h.lookup i)
    (kept : Kept base k)
    (site : Site h n d x y i j) (cut : h.lookup x=some (sepRow a b))
    (sibling : Foot addr src h l p B)
    (supply : ∀e∈nodes l,∀v arg,src e v arg → Supply addr slot fb tag base e v arg) :
    Site (mask k C) n d x y i j ∧
    (mask k C).lookup x=some (sepRow a b) ∧
    Ready addr slot fb tag (outside (mask k C) d x y) l p.node p.low p.high ∧
    (∀i∈A,i≠leaf → (outside k d x y).lookup i=h.lookup i) ∧
    Kept base (outside k d x y) := by
  have trunk (u) (hu : u∈branchArea n d x y) : (mask k C).lookup u=h.lookup u := by
    have ua : u∉A := fun mem => Finset.disjoint_left.mp off hu (Finset.mem_union_left _ mem)
    have uc : u∉C := fun mem => ua (small (Finset.mem_insert_of_mem mem))
    have ul : u≠leaf := fun eq => ua (small (Finset.mem_insert.mpr (.inl eq)))
    rw [mask_lookup,ite_eq_right uc]
    exact same _ (Finset.mem_union_left _ hu) ul
  have incl : touch C d x y ⊆ branchArea n d x y ∪ (A∪B) := by
    intro u hu
    simp only [branchArea,touch,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] at hu ⊢
    rcases hu with rfl | rfl | rfl | mem
    · tauto
    · tauto
    · tauto
    exact .inr (.inl (small (Finset.mem_insert_of_mem mem)))
  have far : Kept base (outside (mask k C) d x y) := by
    rw [←apart]
    exact restrict kept (apart_.mono_right incl)
  refine ⟨site.move trunk,(trunk _ (by simp [branchArea,touch])).trans cut,
    (sibling.under (fun e he v a have_ => (supply e he v a have_).mono far) ?_).ready,
    ?_,?_⟩
  · intro u hu
    have ua : u∉A := fun mem => Finset.disjoint_left.mp side_ mem hu
    have ul : u≠leaf := fun eq => ua (small (Finset.mem_insert.mpr (.inl eq)))
    have no : u∉touch C d x y := by
      have avoid : u∉branchArea n d x y :=
        fun mem => Finset.disjoint_left.mp off mem (Finset.mem_union_right _ hu)
      have uc : u∉C := fun mem => ua (small (Finset.mem_insert_of_mem mem))
      simp only [branchArea,touch,Finset.mem_insert,Finset.notMem_empty,or_false] at avoid ⊢
      tauto
    rw [←apart,mask_lookup,ite_eq_right no]
    exact same _ (Finset.mem_union_right _ (Finset.mem_union_right _ hu)) ul
  · intro u hu ul
    have no : u∉branchArea n d x y :=
      fun mem => Finset.disjoint_left.mp off mem (Finset.mem_union_left _ hu)
    have no' : u∉touch ∅ d x y := fun mem => no (Finset.mem_insert_of_mem mem)
    have eq : outside k d x y=mask k (touch ∅ d x y) := by rw [apart,zero]
    rw [eq,mask_lookup,ite_eq_right no']
    exact same _ (Finset.mem_union_right _ (Finset.mem_union_left _ hu)) ul
  · have eq : outside k d x y=mask k (touch ∅ d x y) := by rw [apart,zero]
    rw [eq]
    exact restrict kept (apart_.mono_right fun _ mem => Finset.mem_union_left _ (Finset.mem_insert_of_mem mem))

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
