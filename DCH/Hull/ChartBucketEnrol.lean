module

public import DCH.Hull.ChartBucketSplitKey
public import DCH.Hull.ChartBucketEnrolRef
import Mathlib.Tactic

/-! Register a freshly allocated resident. The proof tracks the four
new descriptor and incidence rows as well as the write in the resident.
Their freshness matters both for the historical keys and for the other
residents sharing the same heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Enrol
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open Registry.Native hiding At
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom)
open scoped Classical

structure Added (c : Config) (u r : ℕ) (h k : Rows 6) (db : DB) (d : Registry.Native.Directory)
    (row : Fin 6→Word) : Prop where
  registry : Registry.Native.At d (moreExtra c.extra (.head u)) k db.links
  closed : Closed d db.links
  live : d.nodes.live=insert (.head u) c.registry.nodes.live
  old : ∀v∈c.registry.nodes.live,d.nodes.address v=c.registry.nodes.address v
  head : ∃v,k.lookup (d.nodes.address (.head u))=some v ∧ v 3=.ptr r
  back : k.lookup r=some (Function.update row 4 (.ptr (d.nodes.address (.head u))))
  same : ∀i∈h.keys,i≠r → k.lookup i=h.lookup i
  storage : ∃F : Finset ℕ,F.card=4 ∧ Disjoint h.keys F ∧ k.keys=h.keys∪F ∧
    BucketMemory.Native.storage d=BucketMemory.Native.storage c.registry∪F

variable {c : Config} {u r : ℕ} {db : DB}

theorem register_runs (s : Registry.Native.Mem) (v : Registry.Native.At c.registry c.extra s.heap db.links)
    (closed : Closed c.registry db.links) (unused : ¬c.active u) (free : r∉storage c.registry)
    (row : Fin 6→Word) (read : s.heap.lookup r=some row) (ptr : s.reg 0=.ptr r) :
    ∃t d,(register true).Runs s t 51 (s.size+4) ∧ Added c u r s.heap t.heap db d row ∧
      t.reg 0=.ptr r := by
  obtain ⟨t,d,go,out,back⟩ := register_ref (u:=.head u) (c:=c) s v closed unused free row read ptr
  obtain ⟨hdr,rd,origin,_⟩ := out.head
  exact ⟨t,d,go,⟨out.registry,out.closed,out.live,out.old,⟨hdr,rd,origin⟩,out.back,out.same,
    out.storage⟩,back⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Enrol
