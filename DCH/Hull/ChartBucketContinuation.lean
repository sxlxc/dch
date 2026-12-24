module

public import DCH.Hull.ChartBucketPairArchive
import Mathlib.Tactic

/-! Structural updates preserve report and line handles, even across
changes to the root, page directory and payload footprint. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

structure Continuation (c post : Config) (q q' : Rows 6) (fb : Row) : Prop where
  reads : Preserves q q'
  point : post.point=c.point
  tag : post.tag=c.tag
  exponent : post.exponent=c.exponent
  line : ∀j,post.line j ↔ c.line j
  labels : ∀j,c.line j → post.registry.nodes.address (.line j)=c.registry.nodes.address (.line j)
  gone : ∀w ids,Packet.LineStack c q w ids → Packet.LineStack post q' w ids
  born : ∀ticket w rs,Stream.Input c q fb ticket w rs → Stream.Input post q' fb ticket w rs
  logical : ∀epoch ids ticket rs,Stream.Legal c epoch ids ticket rs → Stream.Legal post epoch ids ticket rs

variable {c post final_ : Config} {q q' q'' h k : Rows 6} {fb : Row}

theorem Continuation.id (c : Config) (q : Rows 6) (fb : Row) : Continuation c c q q fb :=
  ⟨fun _ _ rd => rd,rfl,rfl,rfl,fun _ => Iff.rfl,fun _ _ => rfl,
    fun _ _ arg => arg,fun _ _ _ arg => arg,fun _ _ _ _ ok => ok⟩

theorem Continuation.trans (a : Continuation c post q q' fb) (b : Continuation post final_ q' q'' fb) :
    Continuation c final_ q q'' fb :=
  ⟨fun i v rd => b.reads _ _ (a.reads i v rd),b.point.trans a.point,b.tag.trans a.tag,
    b.exponent.trans a.exponent,fun j => (b.line j).trans (a.line j),
    fun j live => (b.labels _ ((a.line j).mpr live)).trans (a.labels _ live),
    fun _ _ gone => b.gone _ _ (a.gone _ _ gone),fun _ _ _ born => b.born _ _ _ (a.born _ _ _ born),
    fun _ _ _ _ ok => b.logical _ _ _ _ (a.logical _ _ _ _ ok)⟩

theorem Enrol.Added.continuation {u r db d row} (add : Enrol.Added c u r h k db d row)
    (root : Word) (keep : Preserves q q') : Continuation c (Enrol.expand c d u r root) q q' fb :=
  ⟨keep,rfl,rfl,rfl,add.line_iff,fun _ live => add.old _ live,fun _ _ => add.lines _ keep,
    fun _ _ _ => add.reports _ keep,fun _ _ _ _ => LeafPage.legal add root⟩

end DCH.Primal.Physical.ChartIndex.Buckets
