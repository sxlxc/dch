module

public import DCH.Hull.ChartBucketRenewRecover
public import DCH.Hull.ChartBucketSplitSweep
import Mathlib.Tactic

/-! A native publication from an owned archive after inserting the
endpoints. The final representation is on the owned heap alone, so
the caller can use the same frame for a sequence of commands. -/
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

open Perturb Filter Maintenance
variable {ids : List ℕ} {ticket : Point→ℕ} {rs : List Report} {M : ℕ}

def allowance (M : ℕ) (c : Config) (idx : Epoch) (ids : List ℕ) (ticket : Point→ℕ)
    (rs : List Report) :=
  let live := Stream.removed c (Stream.inserted c idx rs) ids
  let failed := Batch.failures c live (Stream.schedule c live ticket rs)
  Stream.cost M c.exponent rs.length (ids.length+Stream.count rs) failed.length

structure Applied (M : ℕ) (c : Config) (idx : Epoch) (q : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) (own after : Rows 6)
    (m b : Fleet) (e : Extras) (side : Word) (time : ℕ) (head : Word) : Prop where
  catalog : ∀src, Support.Catalog c src (Stream.inserted c idx rs) fb → Stream.Keys c q src fb head rs →
    Support.Catalog (atExtra c e) src (Stream.actual c idx ids ticket rs) fb
  untouched : Batch.Unchanged (Stream.commands c (Stream.inserted c idx rs) ids ticket rs) c.extra e
  transition : (atExtra c e).step own after m b (Stream.actual c idx ids ticket rs).db
  state : Archive (atExtra c e) after b (Stream.actual c idx ids ticket rs) q fb
  ready : Stream.Stable (atExtra c e) after b (Stream.actual c idx ids ticket rs) fb side
  current : Packet.Current (atExtra c e) (Stream.actual c idx ids ticket rs)
  capacity : Stream.Capacity (atExtra c e) (Stream.actual c idx ids ticket rs)
  space : c.space after b≤c.space own m+7*(ids.length+Stream.count rs)
  paid : time+c.potential b (Stream.actual c idx ids ticket rs)≤
    c.potential m (Stream.inserted c idx rs)+allowance M c idx ids ticket rs+49
  shadow : ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c idx η ids ticket rs,p.Simple →
    (Stream.actual c idx ids ticket rs).real c.tag η=Relabel.mutable p.old.state.order p.final ∧
    p.Published ∧
    allowance M c idx ids ticket rs=Stream.cost M c.exponent rs.length
      (ids.length+(reportHandles p.old.state.tag p.born).length) p.tested.length

theorem billed (large : 256≤c.exponent) (ids : List ℕ) (ticket : Point→ℕ)
    (rs : List Report) (idx : Epoch) (M : ℕ) :
    ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c idx η ids ticket rs,
    allowance M c idx ids ticket rs=Stream.cost M c.exponent rs.length
      (ids.length+(reportHandles p.old.state.tag p.born).length) p.tested.length := by
  filter_upwards [Stream.final_real large idx ids ticket rs] with η same
  intro p
  rw [Stream.Plan.born,Stream.handles,←(same p).2]
  rfl

theorem install_runs (compareTime : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=M)
    (large : 256≤c.exponent) (s : Stream.Mem) (union : s.heap=own ∪ frame)
    (dis : own.Disjoint frame) (old : Archive c own m (Stream.inserted c idx rs) q fb)
    (ready : Stream.Stable c own m (Stream.inserted c idx rs) fb (s.reg (Stream.high 2)))
    (ptr : s.reg (Stream.high 1)=c.root) (gone : Packet.LineStack c q (Stream.oldLines s) ids.reverse)
    (born : Stream.Input c q fb ticket (s.reg (Stream.high 0)) rs)
    (logical : Stream.Legal c idx ids ticket rs) :
    ∃t b e time after,Stream.transaction.Runs s t time
        (Stream.maximum c own m ids rs+frame.keys.card) ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Applied M c idx q fb ids ticket rs own after m b e (s.reg (Stream.high 2)) time (s.reg (Stream.high 0)) := by
  have keep : Preserves own s.heap := union.symm ▸ First.retain own frame
  obtain ⟨t,b,e,time,run,done⟩ := Stream.install_runs large s
    (LeafPage.lift_archive old keep) (Split.Log.extended ready keep) ptr gone born logical
  rw [compareTime] at done
  have step := done.completed.step
  have space := done.physical
  rw [union] at step space
  obtain ⟨after,back,apart,change,here,side,bound⟩ :=
    recover old ready dis step done.state space
  refine ⟨t,b,e,time,after,run.mono le_rfl ?_,back,apart,done.completed.catalog,done.completed.untouched,
    change,here,side,done.completed.current,done.completed.capacity,bound,?_,?_⟩
  · unfold Stream.maximum
    rw [union,First.room old dis]
    omega
  · rw [Nat.add_assoc]
    exact done.completed.paid
  · filter_upwards [done.shadow,billed large ids ticket rs idx M] with η shadow bill
    intro p simple
    obtain ⟨match_,published,_⟩ := shadow p simple
    exact ⟨match_,published,bill p⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Renew
