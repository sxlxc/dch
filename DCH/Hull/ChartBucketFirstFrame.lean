module

public import DCH.Hull.ChartBucketFirstPublish
import Mathlib.Tactic

/-! Run the publication with an arbitrary disjoint caller frame. The
caller rows form a read-only part of the enlarged archive. Subtract
them again from the returned heap and separate their space charge. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.First
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory.Native.Historical (Preserves)
open DCH.Primal.Physical.ChartIndex.Buckets.Stream (Mem)
open scoped Classical

variable {c : Config} {epoch : Epoch} {q own frame h : Rows 6} {fb : Row} {m : Fleet}
variable {ids : List ℕ} {ticket : Point→ℕ} {N : ℕ} {r : Report}

theorem retain (own frame : Rows 6) : Preserves own (own ∪ frame) := by
  intro j v rd
  rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)]
  exact rd

theorem recover (dis : own.Disjoint frame) : Preserves frame (own ∪ frame) := by
  rw [Finmap.union_comm_of_disjoint dis]
  exact retain _ _

theorem extract (saved : Preserves frame h) :
    ∃after,h=after ∪ frame ∧ after.Disjoint frame := by
  refine ⟨PairPage.mask h frame.keys,?_,?_⟩
  · apply Finmap.ext_lookup
    intro j
    by_cases hj : j∈frame
    · obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hj
      have off : j∉PairPage.mask h frame.keys := by
        rw [←Finmap.mem_keys,PairPage.mask_keys]
        exact fun mem => (Finset.mem_sdiff.mp mem).2 hj
      rw [Finmap.lookup_union_right off,rd]
      exact saved _ _ rd
    · have off : j∉frame.keys := hj
      simp only [Finmap.lookup_union_left_of_not_in hj,PairPage.mask_lookup,ite_eq_right off]
  · intro j hj
    rw [←Finmap.mem_keys,PairPage.mask_keys] at hj
    exact (Finset.mem_sdiff.mp hj).2

theorem attach (old : Archive c own m epoch q fb) (dis : own.Disjoint frame) :
    Archive c (own ∪ frame) m epoch (q ∪ frame) fb := by
  apply Enrol.enlarge (LeafPage.lift_archive old (retain _ _)) _ (retain _ _)
  · apply Finset.disjoint_left.mpr
    intro j hit live
    rw [Finmap.keys_union] at hit
    rcases Finset.mem_union.mp hit with cell|ext
    · exact Finset.disjoint_left.mp old.apart cell live
    · exact dis j (old.index.joint.live live) ext
  · intro j v rd
    by_cases hj : j∈q
    · rw [Finmap.lookup_union_left hj] at rd
      exact retain _ _ _ _ (old.reads _ _ rd)
    · rw [Finmap.lookup_union_right hj] at rd
      exact recover dis _ _ rd

theorem room (old : Archive c own m epoch q fb) (dis : own.Disjoint frame) :
    c.space (own ∪ frame) m=c.space own m+frame.keys.card := by
  have split : (own ∪ frame).keys \ c.area m=(own.keys \ c.area m) ∪ frame.keys := by
    ext j
    simp only [Finmap.keys_union,Finset.mem_sdiff,Finset.mem_union]
    have off (hit : j∈frame.keys) (live : j∈c.area m) := dis j (old.index.joint.live live) hit
    tauto
  have apart : Disjoint (own.keys \ c.area m) frame.keys := by
    exact Finset.disjoint_left.mpr fun j hit => dis j (Finset.mem_sdiff.mp hit).1
  unfold Config.space BucketMemory.Native.overhead
  rw [split,Finset.card_union_of_disjoint apart]
  unfold Config.area
  omega

theorem lines {w q'} (keep : Preserves q q') (stack : Packet.LineStack c q w ids) :
    Packet.LineStack c q' w ids := by
  induction ids generalizing w with
  | nil => exact stack
  | cons j js ih =>
    obtain ⟨i,row,rfl,rd,live,ptr,tail⟩ := stack
    exact ⟨i,row,rfl,keep _ _ rd,live,ptr,ih tail⟩

theorem arcs {w xs q'} (keep : Preserves q q') (stack : Packet.ArcStack c q fb ticket w xs) :
    Packet.ArcStack c q' fb ticket w xs := by
  induction xs generalizing w with
  | nil => exact stack
  | cons z zs ih =>
    obtain ⟨i,row,rfl,rd,live,ptr,pair,tail⟩ := stack
    exact ⟨i,row,rfl,keep _ _ rd,live,ptr,Payload.pair_mono pair keep,ih tail⟩

theorem reports {w rs q'} (keep : Preserves q q') (stack : Stream.Input c q fb ticket w rs) :
    Stream.Input c q' fb ticket w rs := by
  induction rs generalizing w with
  | nil => exact stack
  | cons z zs ih =>
    obtain ⟨i,row,rfl,rd,pair,arc,tail⟩ := stack
    exact ⟨i,row,rfl,keep _ _ rd,Payload.pair_mono pair keep,arcs keep arc,ih tail⟩

theorem framed_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (s : Mem) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch q fb) (large : 256≤c.exponent)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket [r])
    (gone : Packet.LineStack c q (Stream.oldLines s) ids.reverse)
    (born : Stream.Input c q fb ticket (s.reg (Stream.high 0)) [r]) :
    ∃t post b q' k after,
      publish.Runs s t k (Stream.maximum c own m ids [r]+92+frame.keys.card) ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Published N c epoch r (q ∪ frame) fb ids ticket s t m post b q' k := by
  have archive := attach old dis
  rw [←union] at archive
  obtain ⟨t,post,b,q',k,run,done⟩ := publish_runs limit s archive large empty blank logical
    (lines (retain q frame) gone) (reports (retain q frame) born)
  have off : q.Disjoint frame := fun j hit => dis j (Payload.kept old.reads hit)
  obtain ⟨after,eq,apart⟩ := extract (frame:=frame)
    (fun j v rd => done.current.reads _ _ (done.reads _ _ (recover off j v rd)))
  refine ⟨t,post,b,q',k,after,run.mono le_rfl ?_,eq,apart,done⟩
  unfold Stream.maximum
  rw [union,room old dis]
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.First
