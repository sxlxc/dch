module

public import DCH.Hull.ChartLineReturn
import Mathlib.Tactic

/-! Recover the caller's heap after the rank update. Ticket and roster addresses remain outside the new rank, owner and descriptor regions. -/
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

structure Restored (c : Config) (h k frame z next_ : Rows 6) (D : TicketTree.Directory)
    (xs : List ℕ) : Prop where
  split : k=h ∪ frame
  apart : h.Disjoint frame
  read : ∀l,Footprint c z next_ l → h.lookup l=k.lookup l
  away : ∀l,l∈D.area ∨ l∈xs → ¬ Footprint c z next_ l
  tickets : ∀l∈D.ids,h.lookup l=k.lookup l


theorem Returned.restore (ret : Returned h k w book z next_ a)
    (safe : Outside c owned w book D xs)
    (eq : h=owned ∪ frame) (apart : owned.Disjoint frame)
    (area : ∀l,l∈D.area ∨ l∈xs → l∈owned) (hit : a∈D.ids)
    (stable : ∀l∈h.keys,l∉storage c.registry → l∉storage b.registry) :
    ∃after,Restored b after k frame z next_ D xs := by
  have own (l) (mem : l∈D.ids) := area l (.inl (Finset.mem_union_left _ mem))
  have old (l) (hl : l∈frame) : l∈h.keys ∧ ¬ Footprint c w book l := by
    rw [eq,Finmap.keys_union]
    exact ⟨Finset.mem_union_right _ hl,fun h => apart l (safe.clean l h).1 hl⟩
  have advance (l) (hl : l∈h.keys) (no : ¬ Footprint c w book l) : ¬ Footprint b z next_ l := by
    have miss := ret.off l hl ⟨fun m => no (.inl m),fun m => no (.inr (.inl m))⟩
    exact fun h => h.elim miss.1 (fun u => u.elim miss.2 (stable _ hl fun m => no (.inr (.inr m))))
  have keep : Preserves frame k := by
    intro l u rd
    have live := Finmap.mem_of_lookup_eq_some rd
    obtain ⟨hl,no⟩ := old l live
    rw [ret.rows _ hl ⟨fun m => no (.inl m),fun m => no (.inr (.inl m))⟩
      (fun e => apart l (e.symm ▸ own a hit) live),eq,
      Finmap.lookup_union_right (fun m => apart l m live),rd]
  obtain ⟨after,split_,dis⟩ := First.extract keep
  have read (l) (off : l∉frame) : after.lookup l=k.lookup l := by
    rw [split_,Finmap.union_comm_of_disjoint dis,Finmap.lookup_union_right off]
  refine ⟨after,split_,dis,fun l mem => read _ (fun f =>
    advance _ (old l f).1 (old l f).2 mem),?_,fun l mem => read _ (apart _ (own _ mem))⟩
  intro l mem
  apply advance
  · rw [eq,Finmap.keys_union];exact Finset.mem_union_left _ (area l mem)
  · exact fun h => mem.elim (safe.clean l h).2.1 (safe.clean l h).2.2

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
