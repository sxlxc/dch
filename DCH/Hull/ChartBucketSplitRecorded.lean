module

public import DCH.Hull.ChartBucketSplitNodes
import Mathlib.Tactic

/-! The final stable directory itself supplies all page handles for
the log. The program needs only the pending stack and its parent in
registers. There is no separate input queue or supplied list of page
backlinks. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

variable {c : Config} {d f q h : Rows 6} {m : Fleet} {fb : Row} {N : ℕ}
variable {w : Word} {epoch : Epoch} {x : Leaf}

theorem union (left : Retained c h m d) (right : Retained c h m f) :
    Retained c h m (d ∪ f) ∧ Preserves d (d ∪ f) ∧ Preserves f (d ∪ f) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro j row rd
    by_cases hj : j∈d
    · rw [Finmap.lookup_union_left hj] at rd
      exact left.keep j row rd
    · rw [Finmap.lookup_union_right hj] at rd
      exact right.keep j row rd
  · intro j hj
    rw [Finmap.keys_union] at hj
    exact (Finset.mem_union.mp hj).elim (left.outside j) (right.outside j)
  · intro j row rd
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)]
    exact rd
  · intro j row rd
    by_cases hj : j∈d
    · obtain ⟨v,hit⟩ := Finmap.mem_iff.mp hj
      rw [Finmap.lookup_union_left hj,hit,←left.keep _ _ hit]
      exact right.keep _ _ rd
    · rw [Finmap.lookup_union_right hj];exact rd

theorem recorded_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (large : 256≤c.exponent) (s : Wide) (x : Leaf) (logical : Packet.Current c epoch)
    (old : Archive c s.heap m (staged c epoch x) q fb)
    (ready : Stream.Stable c s.heap m (staged c epoch x) fb w)
    (source : Raw c.page c.tag q fb (s.reg (low 0)) (s.reg (low 1)) (changed c epoch x).events) :
    ∃t b k,dispatch.Runs s t k (c.space s.heap m+(changed c epoch x).events.length+spare c) ∧
      Returned c epoch x q fb w s.heap t.heap m b ∧ estimate N c epoch x m b k := by
  obtain ⟨f,tree,rows,away⟩ := ready.footprint
  have saved : Retained c s.heap m q :=
    ⟨old.reads,fun _ hj => Or.inr (Finset.disjoint_left.mp old.apart hj)⟩
  obtain ⟨whole,left,right⟩ := union saved (show Retained c s.heap m f from ⟨rows,away⟩)
  apply dispatch_runs limit large s x logical old ready whole (source.mono left)
  intro e he j hj
  have mem := event_nodes large x logical e he j hj
  obtain ⟨v,rd,link⟩ := tree.links j mem
  exact ⟨old.index.routing.active j mem,v,right _ v rd,link⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
