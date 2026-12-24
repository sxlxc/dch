module

public import DCH.Hull.ChartLineLaunch
public import DCH.Hull.ChartBucketFirstFrame
import Mathlib.Tactic

/-! A descriptor points back to a cell disjoint from the registry. Distinct points have distinct cells because each cell returns to exactly one descriptor. -/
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

def name (c : Config) (B : TicketBook) (q : Point) := c.registry.nodes.address (.line (B.tag q))

structure Here (c : Config) (B : TicketBook) (h book : Rows 6) (g : Point → ℕ) (q : Point) : Prop where
  active : c.line (B.tag q)
  forward : ∃v,h.lookup (name c B q)=some v ∧ v 3=.ptr (g q) ∧
    v 4=.scalar q.1 ∧ v 5=.scalar q.2
  reverse : ∃v,book.lookup (g q)=some v ∧ v 4=.ptr (name c B q)

structure Cells (c : Config) (B : TicketBook) (h book : Rows 6) (g : Point → ℕ) : Prop where
  kept : Preserves book h
  apart : ∀i∈book,i∉storage c.registry
  all_ : ∀q∈B.domain,Here c B h book g q

theorem Here.live (ok : Here c B h book g q) : g q∈book := by
  obtain ⟨_,rd,_⟩ := ok.reverse
  exact Finmap.mem_of_lookup_eq_some rd

theorem Cells.injective (ok : Cells c B h book g) : Set.InjOn g B.domain := by
  intro p hp q hq eq
  obtain ⟨v,rd,to_⟩ := (ok.all_ p hp).reverse
  obtain ⟨u,hit,from_⟩ := (ok.all_ q hq).reverse
  rw [eq] at rd
  cases Option.some.inj (rd.symm.trans hit)
  have tag : Ref.line (B.tag p)=Ref.line (B.tag q) :=
    c.registry.nodes.distinct (ok.all_ p hp).active (ok.all_ q hq).active
      (Word.ptr.inj (to_.symm.trans from_))
  exact named_inj B hp hq (Ref.line.inj tag)

theorem Cells.empty (c : Config) (h : Rows 6) (g : Point → ℕ) : Cells c .empty h ∅ g := by
  refine ⟨?_,?_,?_⟩
  · intro i v rd;simp at rd
  · simp [Finmap.mem_iff]
  · intro q mem
    obtain ⟨i,hi⟩ := mem
    change none=some i at hi
    contradiction

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
