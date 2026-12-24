module

public import DCH.Hull.ChartBucketFrame
import Mathlib.Tactic

/-! Reclaim the full argument packet after the edit. The retained
archive has its original domain. In particular repeated publications
do not retain the temporary rows via historical endpoint handles. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Payload
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open Batch (Cell Edits Extras atExtra)
open Arena (clearedRows)
open scoped Classical

variable {c : Config} {fb : Row} {q base h view k : Rows 6} {ids : List ℕ} {epoch : Epoch} {m b : Fleet}
variable {db : DB} {e : Extras}

theorem Temp.survive (ok : Temp base q h view ids) (old : At c base m epoch)
    (step : (atExtra c e).step h k m b db) :
    Arena.SpineAt (F:=4) 5 k ids := by
  apply spine_mono ok.spine
  intro j hj
  have hit := List.mem_toFinset.mpr hj
  exact step.frame.rows _ (ok.physical.live hit) (Finset.disjoint_left.mp (ok.free old) hit)

theorem Temp.release (ok : Temp base q h view ids) (old : At c base m epoch)
    (step : (atExtra c e).step h k m b db) :
    (atExtra c e).step base (clearedRows k ids) m b db := by
  have away : Disjoint ids.toFinset (c.area b) := Finset.disjoint_left.mpr fun _ hi =>
    step.frame.free (ok.physical.live hi) (Finset.disjoint_left.mp (ok.free old) hi)
  have after_ (j) (hj : j∉ids.toFinset) : (clearedRows k ids).lookup j=k.lookup j := by
    rw [Arena.clearedRows_lookup];exact ite_eq_right (fun x => hj (List.mem_toFinset.mpr x))
  have first (j) (hj : j∈base.keys) := ok.physical.frame j hj
  have keys : (clearedRows k ids).keys\c.area b=base.keys\c.area m := by
    rw [Arena.clearedRows_keys]
    ext i
    have eq := Finset.ext_iff.mp step.frame.keys i
    rw [ok.physical.keys] at eq
    have dis (hi : i∈base.keys) := Finset.disjoint_left.mp ok.physical.fresh hi
    unfold Config.area
    simp only [Finset.mem_sdiff,Finset.mem_union] at *;tauto
  have inFleet (j) (hj : j∈c.pages) (r) (hr : r∈(m j).region j) : r∈c.area m :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,hr⟩)
  have inFleet' (j) (hj : j∈c.pages) (r) (hr : r∈(b j).region j) : r∈c.area b :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j,hj,hr⟩)
  refine ⟨step.joint.mono (fun j hj => after_ j (Finset.disjoint_right.mp away hj)),step.aligned,
    ⟨keys,?_⟩,step.headers,?_,?_,step.dormant,?_⟩
  · intro j hj free
    have miss := Finset.disjoint_left.mp ok.physical.fresh hj
    exact (after_ _ miss).trans ((step.frame.rows _ (ok.physical.keys ▸ Finset.mem_union_left _ hj) free).trans (first _ hj))
  · intro j hj
    exact (after_ _ (Finset.disjoint_right.mp away (inFleet' _ hj _ (Finset.mem_insert_self ..)))).trans
      ((step.pages _ hj).trans (first _ (old.joint.live (inFleet _ hj _ (Finset.mem_insert_self ..)))))
  · intro j hj
    have outMem := inFleet' j hj (b j).header (by simp [ResidentFleet.Slot.region,SecondaryHeader.names])
    rw [step.headers] at outMem
    have inMem := old.joint.live (inFleet j hj (m j).header (by simp [ResidentFleet.Slot.region,SecondaryHeader.names]))
    rw [after_ _ (Finset.disjoint_right.mp away outMem),←first _ inMem]
    exact step.extents j hj
  · intro r hr
    have active : c.registry.nodes.address r∈BucketMemory.Native.storage c.registry :=
      BucketMemory.Native.loc_mem c.registry hr none
    exact (after_ _ (Finset.disjoint_right.mp away (Finset.mem_union_right _ active))).trans
      ((step.descriptors _ hr).trans (first _ (BucketMemory.Native.storage_live old.joint.registry active)))

theorem Temp.cost (ok : Temp base q h view ids) (old : At c base m epoch)
    (step : (atExtra c e).step h k m b db) :
    c.space (clearedRows k ids) b+ids.length=c.space k b := by
  have sub := ok.release old step
  have before := ok.space old
  unfold Config.space BucketMemory.Native.overhead at *
  rw [show k.keys\BucketMemory.Native.area c.registry c.pages b=h.keys\BucketMemory.Native.area c.registry c.pages m from step.frame.keys,
    show (clearedRows k ids).keys\BucketMemory.Native.area c.registry c.pages b=base.keys\BucketMemory.Native.area c.registry c.pages m from sub.frame.keys]
  omega

theorem Temp.restore {xs : Edits} (ok : Temp base q h view ids) (old : Archive c base m epoch q fb)
    (plain : NoScalar view ids) (step : (atExtra c e).step h k m b (Batch.result c epoch xs).db)
    (done : Archive (atExtra c e) k b (Batch.result c epoch xs) view fb) :
    Archive (atExtra c e) (clearedRows k ids) b (Batch.result c epoch xs) q fb := by
  have final := ok.release old.index step
  have out (j) (hj : j∈q.keys) := Finset.disjoint_left.mp old.apart hj
  have live (j) (hj : j∈q.keys) := kept old.reads hj
  have eq := tree c epoch xs
  have route : Routing (atExtra c e) base m epoch :=
    ⟨old.index.routing.rows,old.index.routing.active⟩
  have rows := route.after final
  refine ⟨⟨?_,final.joint,final.aligned,done.index.valid,done.index.distinct,done.index.bound⟩,
    done.dense,old.fallback,?_,?_,?_,?_⟩
  · refine ⟨?_,?_⟩
    · rw [eq];exact rows.rows
    · rw [eq];exact rows.active
  · intro j row rd
    have hj := Finmap.mem_of_lookup_eq_some rd
    exact (final.frame.rows j (live j hj) (out j hj)).trans (old.reads _ _ rd)
  · exact Finset.disjoint_left.mpr fun j hj => final.frame.free (live j hj) (out j hj)
  · intro j hj
    obtain ⟨l,r,lo,hi,x,y⟩ := (done.endpoints j hj).keys
    exact ⟨l,r,lo,hi,side_only ok.archive plain x,side_only ok.archive plain y⟩
  · intro j hj
    rw [eq]
    obtain ⟨row,s,aux,l,r,rd,to_,rk,lo,hi,x,y⟩ := old.limits j hj
    have used := old.index.joint.allocated j hj
    obtain ⟨new,read_,_⟩ := (final.joint.fleet.slots (c.page j) used).header
    have same := final.extents (c.page j) used
    rw [final.headers] at read_
    rw [read_,rd] at same
    have port := congrArg Prod.fst (Option.some.inj same)
    refine ⟨new,s,aux,l,r,?_,port.trans to_,rk,lo,hi,x,y⟩
    rw [final.headers]
    exact read_

end DCH.Primal.Physical.ChartIndex.Buckets.Payload
