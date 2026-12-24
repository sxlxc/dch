module

public import DCH.Hull.ChartBucketRenewJournal
import Mathlib.Tactic

/-! Dispatch and execute one publication on a nonempty hierarchy. The
endpoint clock is charged directly to the journal's symbolic call.
The residual allowance records report searches, line operations, and
exactly the failures of this transaction. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys hiding Report
open Growth.Epoch (slot slot_ne)
open Growth.Epoch.Journal (Driver State one)
open Merger.Physical.BridgeCode (Script Atom ops)
open Batch (atExtra Extras)
open scoped Classical

variable {K : ℕ} {c : Config} {idx : Epoch} {q own frame after : Rows 6} {fb : Row} {m b : Fleet}
    {ids : List ℕ} {ticket : Point→ℕ} {N M k : ℕ} {rs : List Report}
    {tree : Sentinels.Symbolic.Tree (k+1)}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j : ℕ}


def driver (cursor : Fin K) (erase : Routine (9+(width+K)) 6) : Driver (width+K) :=
  ⟨Fin.natAdd width cursor,program K,erase⟩

theorem project (state : State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j) (idx : Epoch) (ids) (rs) :
    Stream.actual c idx ids state.book.tag rs=(one state idx (.publish ids rs)).ret.data := by
  unfold Stream.actual
  rw [decode,tags,level]
  rfl

theorem clock_le (state : State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j) (idx : Epoch) (ids) (rs) :
    (keys c idx rs).time≤(one state idx (.publish ids rs)).time := by
  unfold keys
  rw [decode,tags,level]
  simp only [Growth.Epoch.Journal.one,Sentinels.Symbolic.Call.exec,Sentinels.Symbolic.transact]
  omega

def multiplier (N M : ℕ) := rate N M+72

theorem charged (state : State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j) {e time dst head}
    (done : Published N M c idx q fb ids state.book.tag rs own after m b e dst time head) :
    let out := one state idx (.publish ids rs)
    duration N M c idx rs time+(atExtra c e).potential b out.ret.data≤
      c.potential m idx+allowance M c idx ids state.book.tag rs+multiplier N M*out.time := by
  have direct := Nat.mul_le_mul_left (rate N M) (clock_le state decode tags level idx ids rs)
  have pos := Nat.mul_le_mul_left 72
    (Growth.Epoch.Journal.one_pos state idx (.publish ids rs))
  have paid := done.paid
  rw [project state decode tags level] at paid
  dsimp only [duration,multiplier]
  rw [Nat.add_mul]
  unfold work at paid ⊢
  omega

set_option maxRecDepth 4096 in
theorem command_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (state : State hs baseHeap j) (decode : c.point=state.book.decode)
    (tags : c.tag=state.book.tag) (level : c.exponent=j)
    (cursor : Fin K) (erase : Routine (9+(width+K)) 6)
    (s : Work K) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (flag : (driver cursor erase).Guard s)
    (old : Archive c own m idx q fb) (large : 256≤j)
    (ready : Stream.Stable c own m idx fb (s.extra (operand K 2)))
    (node : s.extra (operand K 1)=c.root)
    {i : ℕ} {row : Driver.Row} (ptr : s.extra (Fin.natAdd width cursor)=.ptr i)
    (rd : own.lookup i=some row) (tag : row 1=.nil)
    (logical : Stream.Legal c idx ids state.book.tag rs) (ok : Available c idx rs)
    (gone : Packet.LineStack c q (row 2) ids.reverse)
    (born : Stream.Input c q fb state.book.tag (row 3) rs) :
    let G := driver cursor erase
    let cmd := Sentinels.Symbolic.Call.publish ids rs
    let out := one state idx cmd
    ∃t b e time after,
      (G.callee cmd).Runs (G.loaded s i row) t (duration N M c idx rs time)
        (maximum c idx own m ids rs+frame.keys.card) ∧
      (Routine.seq (port 0) (G.fetch.code (port 0)) G.dispatch).Runs
        s t (duration N M c idx rs time+14) (maximum c idx own m ids rs+frame.keys.card) ∧
      t.heap=after ∪ frame ∧ after.Disjoint frame ∧ Preserved (G.loaded s i row) t ∧
      t.extra (operand K 2)=s.extra (operand K 2) ∧
      Published N M c idx q fb ids state.book.tag rs own after m b e (localStore t) time (row 3) ∧
      t.reg (port 5)=.ptr i ∧ t.extra G.cursor=row 0 ∧
      Layer mutableBase j out.ret.data state.book.tag (Arena.project after) c.root ∧
      duration N M c idx rs time+(atExtra c e).potential b out.ret.data≤
        c.potential m idx+allowance M c idx ids state.book.tag rs+multiplier N M*out.time := by
  let G := driver cursor erase
  let cmd := Sentinels.Symbolic.Call.publish ids rs
  have big : 256≤c.exponent := level ▸ large
  obtain ⟨heap,regs,_,_,_,a,b,addr⟩ := G.loaded_ports s i row
  have keep (r) : (G.loaded s i row).extra (operand K r)=s.extra (operand K r) := by
    rw [regs];exact Function.update_of_ne (separated r cursor) ..
  rw [←a] at gone
  rw [←b] at born
  rw [←keep] at ready node
  obtain ⟨t,f,e,time,after,call,eq,apart,same,side,result⟩ :=
    program_runs limit compareTime big (G.loaded s i row) (heap.trans union) dis old ready
      node gone born logical ok
  have loaded : s.heap.lookup i=some row := by rw [union];exact First.retain own frame _ _ rd
  have fetched := G.fetch_runs s ptr loaded
  have branch : decide (row 1=.nil)=Driver.kind cmd := by simp [tag,cmd,Driver.kind]
  have dispatch := G.dispatch_runs flag branch call
  have start := Routine.seq_runs (port 0) fetched dispatch
  have bound : s.size≤maximum c idx own m ids rs+frame.keys.card := call.input_size
  refine ⟨t,f,e,time,after,call,start.mono (by omega) (by omega),
    eq,apart,same,side.trans (keep 2),?_, (same.public_ 5).trans addr,?_,?_,charged state decode tags level result⟩
  · rw [←b];exact result
  · change t.extra (Fin.natAdd width cursor)=_
    rw [same.caller,regs]
    exact Function.update_self ..
  · have layer := result.result.state.index.layer
    change Layer mutableBase c.exponent (Stream.actual c idx ids state.book.tag rs)
      c.tag (Arena.project after) c.root at layer
    rw [project state decode tags level,level,tags] at layer
    exact layer

end DCH.Primal.Physical.ChartIndex.Buckets.Renew.JournalAdapter
