module

public import DCH.Hull.ChartLineCarry
import Mathlib.Tactic

/-! Separate cells survive both registration and rank promotion. Only field four of the ticket can change in this part of the heap. -/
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


variable {next_ z : Rows 6} {l : ℕ}

def SeparateAt (w book : Rows 6) (l : ℕ) := l∉w ∧ l∉book

structure Returned (h k w book z next_ : Rows 6) (a : ℕ) : Prop where
  off : ∀l∈h.keys,SeparateAt w book l → SeparateAt z next_ l
  rows : ∀l∈h.keys,SeparateAt w book l → l≠a → k.lookup l=h.lookup l
  ticket : ∀v,h.lookup a=some v → ∃u,k.lookup a=some u ∧ ∀j : Fin 6,j≠4 → u j=v j

theorem return_heap (add : Change c b h m db a i p)
    (more : Extension h book book') (old : m=w ∪ (book' ∪ frame))
    (eq : k=z ∪ (next_ ∪ frame)) (apart : z.Disjoint (next_ ∪ frame))
    (dis : next_.Disjoint frame) (free : SeparateAt w book a) :
    Returned h k w book z next_ a ∧
    (∀l∈h.keys,SeparateAt w book l → k.lookup l=m.lookup l) := by
  have resident (l) (hl : l∈h.keys) (off : SeparateAt w book l) :
      l∈frame ∧ m.lookup l=frame.lookup l := by
    have no : l∉book' := fun v => off.2 (more.new_ _ v hl)
    have inside : l∈m := Finmap.mem_keys.mp (add.keys hl)
    rw [old,Finmap.mem_union,Finmap.mem_union] at inside
    refine ⟨(inside.resolve_left off.1).resolve_left no,?_⟩
    rw [old,Finmap.lookup_union_right off.1,Finmap.lookup_union_right no]
  have away (l) (hl : l∈h.keys) (sep : SeparateAt w book l) : SeparateAt z next_ l := by
    have mem := (resident l hl sep).1
    exact ⟨fun hz => apart _ hz (Finmap.mem_union.mpr (.inr mem)),fun hn => dis _ hn mem⟩
  have read (l) (hl : l∈h.keys) (sep : SeparateAt w book l) : k.lookup l=m.lookup l := by
    have miss := away l hl sep
    rw [eq,Finmap.lookup_union_right miss.1,Finmap.lookup_union_right miss.2]
    exact (resident l hl sep).2.symm
  refine ⟨⟨away,fun l hl sep ne => (read _ hl sep).trans (add.same l hl ne),?_⟩,read⟩
  intro v rd
  rw [read a (Finmap.mem_of_lookup_eq_some rd) free]
  exact add.ticket v rd

theorem Outside.away (safe : Outside c h w book D xs)
    (prior : l∈D.area ∨ l∈xs) : SeparateAt w book l ∧ l∉storage c.registry := by
  have no (hit : Footprint c w book l) : False :=
    prior.elim (safe.clean _ hit).2.1 (safe.clean _ hit).2.2
  exact ⟨⟨fun m => no (.inl m),fun m => no (.inr (.inl m))⟩,fun m => no (.inr (.inr m))⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
