module

public import DCH.Hull.ChartBucketFirstFrame
public import DCH.Parametric.BucketRestrict
import Mathlib.Tactic

/-! Rebuild the owned archive and navigation witness after removing
the caller frame. Immutable sidecars still refer to the original
history. No routing or payload proof depends on the caller heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic (Report)
open BucketMemory.Native.Historical (Preserves)
open Batch (atExtra Extras)
open scoped Classical

variable {c : Config} {idx out : Epoch} {fb : Row} {q own h after frame : Rows 6}
    {m b : Fleet} {e : Extras} {db : DB}


theorem header_in (c : Config) (m : Fleet) {j : ℕ} (hj : j∈c.pages) :
    (m j).header∈c.area m :=
  Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨j,hj,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)

theorem unframe (old : Archive c own m idx q fb) (dis : own.Disjoint frame)
    (step : (atExtra c e).step (own ∪ frame) (after ∪ frame) m b out.db)
    (apart : after.Disjoint frame) (archive : Archive (atExtra c e) (after ∪ frame) b out q fb)
    (tree : out.tree=idx.tree) :
    Archive (atExtra c e) after b out q fb := by
  have step' := step.restrict old.index.joint.live rfl dis rfl apart
  have routing : Routing (atExtra c e) after b out := by
    have prior : Routing (atExtra c e) own m idx := ⟨old.index.routing.rows,old.index.routing.active⟩
    have near := prior.after step'
    refine ⟨?_,?_⟩
    · rw [tree]
      exact near.rows
    · rw [tree]
      exact near.active
  have now_ := archive.index
  refine ⟨⟨routing,step'.joint,step'.aligned,now_.valid,now_.distinct,now_.bound⟩,
    archive.dense,archive.fallback,?_,archive.apart,archive.endpoints,?_⟩
  · intro j v rd
    have hi := Payload.kept old.reads (Finmap.mem_of_lookup_eq_some rd)
    exact (step'.frame.rows _ hi (Finset.disjoint_left.mp old.apart
      (Finmap.mem_of_lookup_eq_some rd))).trans (old.reads _ _ rd)
  · intro j live
    obtain ⟨base,side,row,l,r,rd,rest⟩ := archive.limits j live
    have free : (b ((atExtra c e).page j)).header∉frame := fun seen =>
      (step.foreign old.index.joint.live rfl dis _ seen).2
        (header_in c b (old.index.joint.allocated _ live))
    rw [Finmap.lookup_union_left_of_not_in free] at rd
    exact ⟨base,side,row,l,r,rd,rest⟩

variable {w : Word} {ids : List ℕ} {ticket : Point→ℕ} {rs : List Report}

theorem recover (old : Archive c own m (Stream.inserted c idx rs) q fb)
    (ready : Stream.Stable c own m (Stream.inserted c idx rs) fb w) (dis : own.Disjoint frame)
    (step : (atExtra c e).step (own ∪ frame) h m b (Stream.actual c idx ids ticket rs).db)
    (archive : Archive (atExtra c e) h b (Stream.actual c idx ids ticket rs) q fb)
    (space : c.space h b≤c.space (own ∪ frame) m+7*(ids.length+Stream.count rs)) :
    ∃after,h=after ∪ frame ∧ after.Disjoint frame ∧
      (atExtra c e).step own after m b (Stream.actual c idx ids ticket rs).db ∧
      Archive (atExtra c e) after b (Stream.actual c idx ids ticket rs) q fb ∧
      Stream.Stable (atExtra c e) after b (Stream.actual c idx ids ticket rs) fb w ∧
      c.space after b≤c.space own m+7*(ids.length+Stream.count rs) := by
  have keep : Preserves frame h := fun i _ rd =>
    (step.foreign old.index.joint.live rfl dis i (Finmap.mem_of_lookup_eq_some rd)).1.trans rd
  obtain ⟨after,rfl,apart⟩ := First.extract keep
  have changed := step.restrict old.index.joint.live rfl dis rfl apart
  have tree : (Stream.actual c idx ids ticket rs).tree=(Stream.inserted c idx rs).tree := by
    rw [←Stream.actual_eq,Payload.tree]
  have here := unframe old dis step apart archive tree
  refine ⟨after,rfl,apart,changed,here,?_,?_⟩
  · rw [←Stream.actual_eq] at changed ⊢
    exact (ready.after changed).relabel e
  · have now_ := First.room here apart
    change c.space (after ∪ frame) b=c.space after b+frame.keys.card at now_
    rw [First.room old dis,now_] at space
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Renew
