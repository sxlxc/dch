module

public import DCH.Hull.ChartBucketFirstJournal
import Mathlib.Tactic

/-! One publication command in the base journal. The index returned
by the callee is the data of the journal's own symbolic evaluator. The
explicit prepayment covers the endpoint, report and resident work,
using precisely the failed tests of this symbolic schedule. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.First.JournalAdapter
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys (Row)
open Growth.Epoch.Journal (Driver State one)
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j K : ℕ}
  {c : Config} {epoch : Epoch} {q own frame : Rows 6} {fb : Row} {m : Fleet}
  {ids : List ℕ} {ticket : Point→ℕ} {N : ℕ} {r : Report}

def allowance (N : ℕ) (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ)
    (r : Report) :=
  let mid := Stream.inserted c epoch [r]
  let live := Stream.removed c mid ids
  let failed := Batch.failures c live (Stream.schedule c live ticket [r])
  Stream.cost N c.exponent 1 (ids.length+Stream.count [r]) failed.length

theorem Delivered.paid {s t : Work K} {post b q' k} (big : 256≤c.exponent)
    (logical : Stream.Legal c epoch ids ticket [r])
    (got : Delivered N c epoch r q frame fb ids ticket s t m post b q' k) :
    k+5+post.potential b (Stream.actual c epoch ids ticket [r])≤
      c.potential m epoch+allowance N c epoch ids ticket r+41494 := by
  obtain ⟨η,⟨p,simple⟩,fee,same⟩ :=
    (logical.and (got.done.paid.and (Stream.final_real big epoch ids ticket [r]))).exists
  have estimate := (fee p simple).2.2
  rw [Stream.Plan.born,Stream.handles,←(same p).2] at estimate
  simp only [allowance]
  omega

def driver (cursor : Fin K) (erase : Routine (9+(width+K)) 6) : Driver (width+K) :=
  ⟨Fin.natAdd width cursor,program K,erase⟩

theorem project (state : State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j) (epoch : Epoch) (ids) (r) :
    Stream.actual c epoch ids state.book.tag [r]=(one state epoch (.publish ids [r])).ret.data := by
  unfold Stream.actual
  rw [decode,tags,level]
  rfl

theorem command_runs (limit : Sentinels.Symbolic.RecordKeys.NavigationCompare.clock=N)
    (state : State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j)
    (cursor : Fin K) (erase : Routine (9+(width+K)) 6)
    (s : Work K) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (flag : (driver cursor erase).Guard s)
    (old : Archive c own m epoch q fb) (large : 256≤j)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    {i : ℕ} {row : Driver.Row} (ptr : s.extra (Fin.natAdd width cursor)=.ptr i)
    (rd : own.lookup i=some row) (tag : row 1=.nil)
    (logical : Stream.Legal c epoch ids state.book.tag [r])
    (gone : Packet.LineStack c q (row 2) ids.reverse)
    (born : Stream.Input c q fb state.book.tag (row 3) [r]) :
    let G := driver cursor erase
    let cmd := Sentinels.Symbolic.Call.publish ids [r]
    let out := one state epoch cmd
    ∃t post b q' k after,
      (G.callee cmd).Runs (G.loaded s i row) t (k+5) (Stream.maximum c own m ids [r]+92+frame.keys.card) ∧
      (Routine.seq (port 0) (G.fetch.code (port 0)) G.dispatch).Runs
        s t (k+19) (Stream.maximum c own m ids [r]+92+frame.keys.card) ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Delivered N c epoch r q frame fb ids state.book.tag (G.loaded s i row) t m post b q' k ∧
      t.reg (port 5)=.ptr i ∧ t.extra G.cursor=row 0 ∧
      Layer mutableBase j out.ret.data state.book.tag (Arena.project t.heap) post.root ∧
      k+5+post.potential b out.ret.data≤
        c.potential m epoch+allowance N c epoch ids state.book.tag r+41494 := by
  let G := driver cursor erase
  let cmd := Sentinels.Symbolic.Call.publish ids [r]
  have big : 256≤c.exponent := level ▸ large
  obtain ⟨heap,regs,_,_,_,a,b,addr⟩ := G.loaded_ports s i row
  rw [←a] at gone
  rw [←b] at born
  obtain ⟨t,post,f,q',k,after,call,eq,apart,result⟩ :=
    program_runs limit (G.loaded s i row) (heap.trans union) dis old big empty blank logical gone born
  have loaded : s.heap.lookup i=some row := by rw [union];exact retain own frame _ _ rd
  have fetched := G.fetch_runs s ptr loaded
  have branch : decide (row 1=.nil)=Driver.kind cmd := by simp [tag,cmd,Driver.kind]
  have dispatch := G.dispatch_runs flag branch call
  have start := Routine.seq_runs (port 0) fetched dispatch
  have bound : s.size≤Stream.maximum c own m ids [r]+92+frame.keys.card := call.input_size
  refine ⟨t,post,f,q',k,after,call,start.mono (by omega) (by omega),
    eq,apart,result,(result.public_ 5).trans addr,?_,?_,?_⟩
  · change t.extra (Fin.natAdd width cursor)=_
    rw [result.caller,regs]
    exact Function.update_self ..
  · have layer := result.done.current.index.layer
    rw [result.done.exponent,result.done.tag,project state decode tags level,level,tags] at layer
    exact layer
  · rw [←project state decode tags level]
    exact result.paid big logical

end DCH.Primal.Physical.ChartIndex.Buckets.First.JournalAdapter
