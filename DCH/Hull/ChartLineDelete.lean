module

public import DCH.Hull.ChartLineFinish
import Mathlib.Tactic

/-! Only rank rows change when retiring an entry. The original roster, ticket coordinates, saved owner links and external frame are readable at return. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}

open Outer.Catalog (TicketBook)
variable {B : TicketBook}
open BucketMemory.Native.Historical (Preserves)
variable {book book' w : Rows 6} {g f : Point → ℕ} {q : Point}
open Outer.Catalog
open Growth.Epoch.Registry (Uptake)
variable {D E : TicketTree.Directory} {xs ys : List ℕ}


variable {next_ z owned : Rows 6} {l : ℕ}

theorem Outside.delete (safe : Outside c owned w book D xs)
    (eq : h=owned ∪ frame) (dis : owned.Disjoint frame)
    (area : ∀l,l∈D.area ∨ l∈xs → l∈owned) (hit : a∈D.ids)
    (contacts : Contacts B h g D)
    {inner_ : Rows 6} (old : h=w ∪ (book ∪ inner_))
    (post : k=z ∪ (book ∪ inner_)) (apart : z.Disjoint (book ∪ inner_)) :
    ∃after,Restored c after k frame z book D xs ∧ Contacts B after g D ∧
      Intact owned after D xs := by
  have inside (l) (hl : l∈h.keys) (off : SeparateAt w book l) : l∈book ∪ inner_ := by
    rw [old,Finmap.keys_union] at hl
    exact (Finset.mem_union.mp hl).resolve_left off.1
  have read (l) (hl : l∈h.keys) (off : SeparateAt w book l) : k.lookup l=h.lookup l := by
    rw [post,Finmap.lookup_union_right (fun m => apart l m (inside _ hl off)),old,
      Finmap.lookup_union_right off.1]
  have live (l) (mem : l∈D.area ∨ l∈xs) : l∈h.keys := by
    rw [eq,Finmap.keys_union];exact Finset.mem_union_left _ (area l mem)
  have same (l) (mem : l∈D.area ∨ l∈xs) : k.lookup l=h.lookup l :=
    read _ (live l mem) (safe.away mem).1
  have never : Returned h k w book z book a := by
    refine ⟨fun l hl off => ⟨fun m => apart l m (inside _ hl off),off.2⟩,
      fun l hl off _ => read l hl off,?_⟩
    exact fun v rd => ⟨v,(same a (.inl (Finset.mem_union_left _ hit))).trans rd,fun _ _ => rfl⟩
  obtain ⟨after,cut⟩ := never.restore (b:=c) safe eq dis area hit (fun _ _ => id)
  have retained (l) (mem : l∈D.area ∨ l∈xs) : after.lookup l=owned.lookup l := by
    have kept := same l mem
    rw [cut.split,Finmap.union_comm_of_disjoint cut.apart,
      Finmap.lookup_union_right (dis _ (area l mem)),eq,Finmap.lookup_union_left (area l mem)] at kept
    exact kept
  refine ⟨after,cut,contacts.transfer (fun l hl =>
    (cut.tickets l hl).trans (same l (.inl (Finset.mem_union_left _ hl)))),?_,
    fun l hl => retained l (.inr hl)⟩
  intro l hl
  rw [Arena.project_lookup,Arena.project_lookup,retained l (.inl hl)]

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
