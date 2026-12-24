module

public import DCH.Hull.ChartBucketRenewStage
public import DCH.Hull.ChartBucketRenewInstall
import Mathlib.Tactic

/-! Physically search the report endpoints, unwind every saved search
path, retire the old lines and publish all arc handles. Both phases
share the caller heap. The archived state and the preserved navigation
registers are returned on the owned portion. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Leaf Report endpoints)
open BucketMemory.Native.Historical (Preserves SideAt)
open Merger.Physical.BridgeCode (Script Atom ops)
open Batch (atExtra Extras)
open Perturb Filter Maintenance
open scoped Classical

variable {c : Config} {idx : Epoch} {fb : Row} {q own frame : Rows 6} {k N M : ℕ}
    {t : Sentinels.Symbolic.Tree (k+1)} {m : Fleet} {rs : List Report} {ticket : Point→ℕ}
    {ids : List ℕ}


def maximum (c : Config) (idx : Epoch) (own : Rows 6) (m : Fleet)
    (ids : List ℕ) (rs : List Report) :=
  Stream.maximum c own m ids rs+peak c idx rs

theorem saved (u : Mem) (v : Stream.Mem) (i : Fin 7) :
    (v.extend (u.extra (R:=Stream.R+5) (K:=8))).reg (high i)=u.reg (high i) := by
  have eq : high i=Fin.natAdd (Stream.R+5) (Fin.natAdd 1 i) := by
    apply Fin.ext
    change PageKeyMachine.Width+65+i.val=PageKeyMachine.Width+64+(1+i.val)
    omega
  rw [eq]
  simp [Store.extend,Store.extra]

structure Published (N M : ℕ) (c : Config) (idx : Epoch) (q : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) (own after : Rows 6)
    (m b : Fleet) (e : Extras) (dst : Mem) (time : ℕ) (head : Word) : Prop where
  root : dst.reg (high 1)=c.root
  result : Applied M c idx q fb ids ticket rs own after m b e (dst.reg (high 2)) time head
  paid : work N M c idx rs+18+time+(atExtra c e).potential b (Stream.actual c idx ids ticket rs)≤
    c.potential m idx+allowance M c idx ids ticket rs+work N M c idx rs+67

theorem publish_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (s : Mem) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m idx q fb) (ready : Stream.Stable c own m idx fb (s.reg (high 2)))
    (ptr : s.reg (high 1)=c.root) (gone : Packet.LineStack c q (s.reg (high 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (s.reg (high 0)) rs)
    (logical : Stream.Legal c idx ids ticket rs) (ok : Available c idx rs) :
    ∃dst b e time after,
      publish.Runs s dst (work N M c idx rs+18+time)
        (maximum c idx own m ids rs+frame.keys.card) ∧
      dst.heap=after ∪ frame ∧ after.Disjoint frame ∧ dst.reg (high 2)=s.reg (high 2) ∧
      Published N M c idx q fb ids ticket rs own after m b e dst time (s.reg (high 0)) := by
  have keep : Preserves own s.heap := union.symm ▸ First.retain own frame
  obtain ⟨u,first,one⟩ := stage_runs limit compareTime s (LeafPage.lift_archive old keep)
    (Split.Log.extended ready keep) ptr born ok
  obtain ⟨arch,side,_⟩ := next_state old ready ok
  rw [←one.saved,one.side] at side
  rw [←one.packet] at born
  rw [←one.lines] at gone
  obtain ⟨v,b,e,time,after,last,eq,apart,done⟩ := install_runs compareTime large (asStream u)
    (one.heap.trans union) dis arch side one.root gone born logical
  let dst := v.extend (u.extra (R:=Stream.R+5) (K:=8))
  have run := Stream.transaction.bank_runs (u.extra (R:=Stream.R+5) (K:=8)) last
  unfold asStream at run
  rw [Store.extend_base] at run
  have both := Routine.seq_runs (high 6) first run
  have size : s.size≤Stream.maximum c own m ids rs+frame.keys.card := by
    have sz : u.size=s.size := congrArg (fun h => h.keys.card) one.heap
    rw [←sz]
    exact last.input_size
  refine ⟨dst,b,e,time,after,both.mono (by omega) ?_,eq,apart,(saved u v 2).trans one.saved,
    (saved u v 1).trans one.resident,?_,?_⟩
  · unfold maximum;omega
  · rw [show dst.reg (high 2)=_ from saved u v 2,one.side,←one.packet]
    exact done
  · have cost := done.paid
    rw [one.potential] at cost
    change _+c.potential b (Stream.actual c idx ids ticket rs)≤_
    omega

end DCH.Primal.Physical.ChartIndex.Buckets.Renew
