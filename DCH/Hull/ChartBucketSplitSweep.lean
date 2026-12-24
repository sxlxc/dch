module

public import DCH.Hull.ChartBucketSplitLogLoop
import Mathlib.Tactic

/-! Every queue row allocated during reversal is returned to the
allocator. The published pages and their immutable keys stay visible.
The temporary high-water space disappears completely on return. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Event
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves)
open Registry.Native (fresh fresh_free)
open Arena (front clearedRows)
open scoped Classical

variable {c : Config} {h k d base view q : Rows 6} {m b : Fleet} {fb : Row}
variable {w parent : Word} {xs : List Event} {ids : List ℕ} {epoch : Epoch} {x : Leaf}

theorem released (old : Archive c base m (staged c epoch x) q fb)
    (done : Archive c k b (inserted c epoch x) q fb)
    (step : c.step base h m b (inserted c epoch x).db) :
    Archive c h b (inserted c epoch x) q fb := by
  have out (j) (hj : j∈q.keys) := Finset.disjoint_left.mp old.apart hj
  have live := Payload.kept old.reads
  refine ⟨old.index.after step done.index.valid done.index.distinct done.index.bound,done.dense,
    old.fallback,?_,?_,done.endpoints,?_⟩
  · intro j row rd
    have hit := Finmap.mem_of_lookup_eq_some rd
    exact (step.frame.rows j (live hit) (out j hit)).trans (old.reads j row rd)
  · exact Finset.disjoint_left.mpr fun j hj => step.frame.free (live hj) (out j hj)
  · intro j hj
    obtain ⟨row,s,aux,l,r,rd,to_,rk,lo,hi,z,y⟩ := old.limits j hj
    have used := old.index.joint.allocated j hj
    obtain ⟨new,read_,_⟩ := (step.joint.fleet.slots (c.page j) used).header
    have same := step.extents (c.page j) used
    rw [step.headers] at read_
    rw [read_,rd] at same
    have port := congrArg Prod.fst (Option.some.inj same)
    refine ⟨new,s,aux,l,r,?_,port.trans to_,rk,lo,hi,z,y⟩
    rw [step.headers]
    exact read_

theorem extended (old : Stream.Stable c base m epoch fb w) (keep : Preserves base h) :
    Stream.Stable c h m epoch fb w := by
  obtain ⟨d,index,held,off⟩ := old.footprint
  exact ⟨d,index,fun j v rd => keep _ _ (held j v rd),off⟩

structure Returned (c : Config) (epoch : Epoch) (x : Leaf) (q : Rows 6) (fb : Row)
    (w : Word) (h k : Rows 6) (m b : Fleet) : Prop where
  archive : Archive c k b (inserted c epoch x) q fb
  step : c.step h k m b (inserted c epoch x).db
  hierarchy : Stream.Stable c k b (inserted c epoch x) fb w
  space : c.space k b≤c.space h m

theorem on_return {s t : Batch.Mem} {N n}
    (old : Archive c base m (staged c epoch x) q fb)
    (ready : Stream.Stable c base m (staged c epoch x) fb w)
    (temp : Payload.Temp base d s.heap view ids)
    (after_ : KeyDone N c epoch x q fb w s t m b n) :
    Arena.SpineAt (F:=4) 5 t.heap ids ∧ Returned c epoch x q fb w base (clearedRows t.heap ids) m b := by
  have step := temp.release (e:=c.extra) old.index after_.step
  have size := temp.cost (e:=c.extra) old.index after_.step
  have space := after_.space
  rw [temp.space old.index] at space
  exact ⟨temp.survive (e:=c.extra) old.index after_.step,
    released old after_.archive step,step,stable ready step rfl,by omega⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
