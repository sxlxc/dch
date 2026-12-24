module

public import DCH.Hull.ChartLineLookup
import Mathlib.Tactic

/-! Ticket insertion into the registry preserves all three regions the primary update needs. This includes descriptors of points that have already been deleted. -/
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


def Footprint (c : Config) (w book : Rows 6) (i : ℕ) :=
  i∈w ∨ i∈book ∨ i∈storage c.registry

theorem Outside.transport (safe : Outside c h w book D xs)
    (ext : Uptake h k xs ys D E) (eq : m=k ∪ frame) :
    Outside c m w book E ys ∧ (∀j,Footprint c w book j → m.lookup j=h.lookup j) := by
  obtain ⟨post,stay⟩ := safe.survive ext
  refine ⟨⟨fun j hj => ⟨?_,(post.clean j hj).2⟩⟩,?_⟩
  · rw [eq,Finmap.keys_union]
    exact Finset.mem_union_left _ (post.clean j hj).1
  · intro j hj
    rw [eq,Finmap.lookup_union_left (Finmap.mem_keys.mp (post.clean j hj).1),stay j hj]

theorem move_stored (old : Stored c h db B) (cells : Cells c B h book g)
    (rank : Preserves w h) (keep : ∀j,Footprint c w book j → k.lookup j=h.lookup j) :
    Stored c k db B ∧ Cells c B k book g ∧ Preserves w k := by
  refine ⟨⟨old.registry.mono ?_,old.closed,old.bound⟩,⟨?_,cells.apart,?_⟩,?_⟩
  · intro j x hx
    exact keep _ (.inr (.inr (loc_mem _ hx _)))
  · intro i u rd
    exact (keep _ (.inr (.inl (Finmap.mem_of_lookup_eq_some rd)))).trans (cells.kept _ _ rd)
  · intro q hq
    obtain ⟨on_,⟨row,read,data⟩,back⟩ := cells.all_ q hq
    have id_ : name c B q∈storage c.registry := loc_mem _ on_ none
    exact ⟨on_,⟨row,(keep _ (.inr (.inr id_))).trans read,data⟩,back⟩
  · intro i u rd
    exact (keep _ (.inl (Finmap.mem_of_lookup_eq_some rd))).trans (rank _ _ rd)

theorem Contacts.more (old : Contacts B h g D) (ext : Preserves h k) : Contacts B k g D := by
  intro q hq
  obtain ⟨i,mem,coord,u,read,back⟩ := old _ hq
  exact ⟨i,mem,coord,u,ext _ _ read,back⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
