module

public import DCH.Hull.ChartLineBirth
import Mathlib.Tactic

/-! A ticket can be linked without changing any incidence lane. Freshness of the four new rows and the fresh owner cell is recorded separately. -/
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


structure Connection (c : Config) (h : Rows 6) (a i : ℕ) (p : Point) : Prop where
  active : c.line i
  cell : ∃v r u w,h.lookup a=some v ∧ v 4=.ptr r ∧
    h.lookup r=some u ∧ u 4=.ptr (c.registry.nodes.address (.line i)) ∧
    r∉storage c.registry ∧
    h.lookup (c.registry.nodes.address (.line i))=some w ∧ w 3=.ptr r ∧
      w 4=.scalar p.1 ∧ w 5=.scalar p.2

structure Change (c b : Config) (h k : Rows 6) (db : Links) (a i : ℕ) (p : Point) : Prop where
  at_ : Registry.Native.At b.registry b.extra k db
  closed : Registry.Native.Closed b.registry db
  old : ∀j,c.line j → b.line j ∧
    b.registry.nodes.address (.line j)=c.registry.nodes.address (.line j)
  heads : ∀u,c.active u →
    b.registry.nodes.address (.head u)=c.registry.nodes.address (.head u)
  live : b.registry.nodes.live=insert (.line i) c.registry.nodes.live
  apart : ∀l∈h.keys,l∉storage c.registry → l∉storage b.registry
  tag : b.tag=c.tag
  after : Connection b k a i p
  same : ∀l∈h.keys,l≠a → k.lookup l=h.lookup l
  ticket : ∀v,h.lookup a=some v → ∃u,k.lookup a=some u ∧ ∀j : Fin 6,j≠4 → u j=v j
  keys : h.keys⊆k.keys
  space : k.keys.card≤h.keys.card+5
  result : (b=c ∧ k=h) ∨ ∃d,b=attach c d i ∧ ¬ c.line i ∧
    ∃row,k.lookup (d.nodes.address (.line i))=some row ∧ row 3=.ptr (fresh h)

def New (c : Config) (h m : Rows 6) (d : Book) (db : Links) (i : ℕ) (p : Point) :=
  Enrol.Extended c (.line i) (fresh h) (blank h) m db d (fun _ => .nil)
    (.scalar p.1) (.scalar p.2)

theorem New.same (add : New c h m d db i p) {l : ℕ} (hl : l∈h.keys) :
    m.lookup l=h.lookup l := by
  have ne : l≠fresh h := fun e => fresh_free _ (e ▸ hl)
  have live : l∈(blank h).keys := by rw [blank_keys];exact Finset.mem_insert_of_mem hl
  exact (Enrol.Extended.same add _ live ne).trans (Finmap.lookup_insert_of_ne _ ne)

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
