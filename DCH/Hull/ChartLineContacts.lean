module

public import DCH.Hull.ChartLinePartition
public import DCH.Hull.ChartTicketOwner
import Mathlib.Tactic

/-! Keep the historical ticket pointers through a physical insertion, including tickets of deleted points. -/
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


def Contacts (B : TicketBook) (h : Rows 6) (g : Point → ℕ) (D : TicketTree.Directory) :=
  ∀q∈B.domain,∃i∈D.ids,D.coord i=q ∧ ∃row,h.lookup i=some row ∧ row 4=.ptr (g q)

structure Outside (c : Config) (h w book : Rows 6) (D : TicketTree.Directory) (xs : List ℕ) : Prop where
  clean : ∀j,j∈w ∨ j∈book ∨ j∈storage c.registry →
    j∈h.keys ∧ j∉D.area ∧ j∉xs

theorem Contacts.keep (ok : Contacts B h g D) (ext : Uptake h k xs ys D E) :
    Contacts B k g E := by
  intro q hq
  obtain ⟨i,hit,key,u,rd,back⟩ := ok _ hq
  obtain ⟨active,coord,stable⟩ := ext.tickets _ hit
  obtain ⟨row,read,same⟩ := stable _ rd
  exact ⟨i,active,coord.trans key,row,read,same.trans back⟩

theorem Outside.survive (safe : Outside c h w book D xs) (ext : Uptake h k xs ys D E) :
    Outside c k w book E ys ∧
      (∀j,j∈w ∨ j∈book ∨ j∈storage c.registry → k.lookup j=h.lookup j) := by
  have saved (j) (mem : j∈w ∨ j∈book ∨ j∈storage c.registry) :=
    ext.outside j (safe.clean j mem).1 (safe.clean j mem).2.1 (safe.clean j mem).2.2
  refine ⟨⟨?_⟩,fun j mem => (saved j mem).1⟩
  intro j mem
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (safe.clean j mem).1)
  exact ⟨Finmap.mem_of_lookup_eq_some ((saved j mem).1.trans rd),(saved j mem).2⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
