module

public import DCH.Hull.ChartBucketSeekInitial
public import DCH.Hull.ChartBucketSeekBound
import Mathlib.Tactic

/-! The first report establishes all extra symbolic and ownership
invariants needed by the positive-height routine. The original input
archive remains the protected source of further endpoint records. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Leaf Report)
open BucketMemory.Native.Historical (Preserves SideAt)
open scoped Classical

def initialRoot (epoch : Epoch) (r : Report) : Parent :=
  Sentinels.Symbolic.pair (First.parent epoch) (First.low epoch r) (First.high epoch r)

theorem initialCached (epoch : Epoch) (r : Report) :
    Cached (First.target epoch r).extents 1 (initialRoot epoch r) := by
  rw [Cached]
  refine ⟨Function.update_self ..,Well.link
    (.tip (t:=First.low epoch r) ?_) (.tip (t:=First.high epoch r) ?_)⟩
  · simp [Cached,First.target,First.parent,First.low,First.staged,First.start,First.reserve,LeafPage.leaf,
      LeafPage.tree,Sentinels.Symbolic.self,Function.update_of_ne]
    rw [Function.update_of_ne (show epoch.tree.fresh≠epoch.tree.fresh+1+1 by omega),Function.update_self]
  · simp [Cached,First.target,First.parent,First.high,First.staged,First.start,First.reserve,LeafPage.leaf,
      LeafPage.tree,Sentinels.Symbolic.self,Function.update_of_ne]

structure Ready (c : Config) (h source : Rows 6) (fb : Row) (epoch : Epoch) (z : Parent) : Prop where
  root : epoch.tree.root=.live 1 z
  cached : Cached epoch.tree.extents 1 z
  term : Terms c h fb 1 z
  editable : Editable c h source fb 0 z
  unused : ¬c.active (epoch.tree.fresh+1)
  logical : Packet.Current c epoch

variable {c post : Config} {epoch : Epoch} {q q' : Rows 6} {fb : Row} {m b : Fleet}
    {r : Report} {ids : List ℕ} {ticket : Point→ℕ} {s t : PairPage.Mem}

theorem seeded (done : First.Done c epoch r q fb s t m post b q')
    (empty : epoch.tree.root=.empty) (ok : Stream.Legal c epoch ids ticket [r])
    (large : 256≤c.exponent) :
    Ready post t.heap q fb (Stream.inserted post epoch [r]) (initialRoot epoch r) := by
  have legal := done.next.logical _ _ _ _ ok
  have size : 256≤post.exponent := by rw [done.next.exponent];exact large
  have current := (legal.post size).2.current
  have after := First.inserted_eq empty legal
  obtain ⟨edit,terms⟩ := initial (z:=initialRoot epoch r) done.origin
  refine ⟨by rw [after];rfl,by rw [after];exact initialCached epoch r,terms,edit,?_,current⟩
  rw [after]
  intro live
  have small := done.reserved _ live
  change (First.target epoch r).fresh+1<(First.target epoch r).fresh at small
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
