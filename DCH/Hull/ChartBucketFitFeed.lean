module

public import DCH.Hull.ChartBucketFitCheck
public import DCH.Hull.ChartBucketRenewStage
import Mathlib.Tactic

/-! Execute a fresh or duplicate endpoint directly from the report
cursor. The seven public registers are exactly those of Renew. The
physical root and sidecar are written back after every search. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}

namespace Feed
open Renew (high Cursor)
open Merger.Physical.BridgeCode (Script Atom ops)
open Sentinels.Symbolic (endpoints)
open Sentinels.Symbolic (Report)

variable {frame : Rows 6} {N M : ℕ} {src dst : Renew.Mem} {rep : Report} {rs : List Report}
    {row : Batch.Cell} {ticket : Point→ℕ} {ids : List ℕ} {cur : Word}


def save : Renew.Code := ops [
  .assignment (.copy (Renew.low 0) (high 1)),.assignment (.copy (Renew.low 1) (high 2))]
def search (field : Fin 6) : Renew.Prog := .seq (high 6) ((Renew.setup field).code (high 6))
  (.seq (high 6) ((execute.bank 2).bank 7) (save.code (high 6)))
def pair : Renew.Prog := .seq (high 6) (search 2) (search 3)
def body : Renew.Prog := .seq (high 6) pair (Renew.advance.code (high 6))
def loop := Routine.repeatWhile Renew.test (high 6) body
def program := Routine.seq (high 6) (Renew.begin_.code (high 6)) loop

def charge (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) := budget N M c epoch x+12
def extra (c : Config) (epoch : Epoch) (x : Leaf) := 44+31*keyTime c epoch x

structure Pins (src dst : Renew.Mem) : Prop where
  packet : dst.reg (high 0)=src.reg (high 0)
  lines : dst.reg (high 3)=src.reg (high 3)

theorem Pins.trans {s u v} (a : Pins s u) (b : Pins u v) : Pins s v :=
  ⟨b.packet.trans a.packet,b.lines.trans a.lines⟩

structure Advanced (c post : Config) (m b : Fleet) (epoch out : Epoch)
    (fb : Row) (q frame : Rows 6) (src dst : Renew.Mem) (cur : Word) (z y : Parent) (a : Layout) (count : ℕ) : Prop where
  state : Framed post b dst.heap frame out fb q y a (dst.reg (high 2))
  cache : Checked post out y
  resume : Continuation c post q q fb
  cursor : Cursor post (dst.reg (high 2)) cur dst
  pins : Pins src dst
  potential : post.potential b out≤c.potential m epoch
  arity : y.2.arity≤z.2.arity+count
  descriptors : Retained c src.heap dst.heap

theorem endpoint_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Framed c m src.heap frame epoch fb q z a w) (valid : Checked c epoch z)
    (cursor : Cursor c w (.ptr j) src) (room : z.2.arity<2*degree c.exponent)
    (field : Fin 6) (rd : q.lookup j=some row) (key : row field=.ptr i)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x))) :
    ∃dst post b y a',(search field).Runs src dst (charge N M c epoch x) (src.size+extra c epoch x) ∧
      Advanced c post m b epoch (Split.inserted c epoch x) fb q frame src dst (.ptr j) z y a' 1 := by
  let v := ((src.put (Renew.low 22) (.ptr i)).put (Renew.low 20) (src.reg (high 1))).put
    (Renew.low 21) (src.reg (high 2))
  have ev : (Renew.setup field).exec src=some v := by
    simp [Renew.setup,ops,Script.exec,Atom.exec,Assignment.eval,v,Store.put,cursor.current,
      old.full.archive.reads _ _ (old.full.payload _ _ rd),key]
  have one : v.reg (Renew.low 22)=.ptr i := by simp [v,Store.put]
  have two : v.reg (Renew.low 20)=c.root := by simp [v,Store.put,cursor.root]
  have three : v.reg (Renew.low 21)=w := by simp [v,Store.put,cursor.nav]
  let h := (v.base (K:=7)).base (K:=2)
  let s := h.base (K:=16)
  have ready : Ready c m (mask s.heap frame.keys) epoch fb q z a w := old.edit
  have union : s.heap=mask s.heap frame.keys ∪ frame := old.split.1
  obtain ⟨result,post,b,y,a',run,ptr,keep,labels,done⟩ := execute_framed limit compareTime union old.split.2 ready
    (h.extra (K:=16)) valid.cached room valid.unused input one two three
  unfold s at run;rw [Store.extend_base] at run
  have inner := execute.bank_runs ((v.base (K:=7)).extra (K:=2)) run
  unfold h at inner;rw [Store.extend_base] at inner
  have outer := (execute.bank 2).bank_runs (v.extra (K:=7)) inner
  rw [Store.extend_base] at outer
  let u := (result.extend ((v.base (K:=7)).extra (K:=2))).extend (v.extra (K:=7))
  let dst := (u.put (high 1) (u.reg (Renew.low 0))).put (high 2) (u.reg (Renew.low 1))
  have exe : save.exec u=some dst := by simp [save,ops,Script.exec,Atom.exec,Assignment.eval,dst,Store.put]
  have all_ := Routine.seq_runs (high 6) ((Renew.setup field).sound (high 6) ev).1
    (Routine.seq_runs (high 6) outer (save.sound (high 6) exe).1)
  have bound : u.size≤space s c epoch x := outer.output_size
  have preserved (j) : u.reg (high j)=src.reg (high j) := by
    simp only [u,high,Store.extend,Fin.addCases_right,Store.extra]
    change v.reg (high j)=src.reg (high j);simp [v,Store.put]
  have reg (j) : u.reg (Renew.low j)=result.reg (port j) := by
    simp only [u,Renew.low,Carry.route,Store.extend,Fin.addCases_left]
  have link : dst.reg (high 2)=result.reg (port 1) := by simp [dst,Store.put,reg]
  have page : dst.reg (high 1)=post.root := by simp [dst,Store.put,reg,ptr]
  refine ⟨dst,post,b,y,a',all_.mono ?_ ?_,?_,done.checked old.edit valid room,done.resume,
    ⟨page,rfl,?_,?_,?_⟩,⟨?_,?_⟩,done.potential,done.arity,labels⟩
  · change 6+1+(budget N M c epoch x+1+4)≤_;unfold charge;omega
  · have eq : s.size=src.size := rfl
    change max src.size (max (space s c epoch x) u.size)≤_
    unfold space extra at *;omega
  · rw [link];exact ⟨keep,done.ready⟩
  all_goals simp [dst,Store.put,preserved,cursor.current,cursor.zero,cursor.flag]
end Feed

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
