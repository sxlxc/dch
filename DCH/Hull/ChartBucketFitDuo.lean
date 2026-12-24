module

public import DCH.Hull.ChartBucketFitFeed
import Mathlib.Tactic

/-! One report consumes two consecutive calls to the endpoint
program. Their emitted root and sidecar pointers are the only search
state carried to the following report. -/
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
variable {s t : PairPage.Mem} {i d n : ℕ} {y : Child} {q' : Rows 6} {p : Cell} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}

namespace Feed
open Renew (high Cursor)
open Merger.Physical.BridgeCode (Script Atom ops)
open Sentinels.Symbolic (Report endpoints)

variable {frame : Rows 6} {N M : ℕ} {src dst : Renew.Mem} {rep : Report} {rs : List Report}
    {row : Batch.Cell} {ticket : Point→ℕ} {ids : List ℕ} {cur : Word}


def next (c : Config) (epoch : Epoch) (rep : Report) :=
  Split.inserted c (Split.inserted c epoch rep.lo) rep.hi
def duration (N M : ℕ) (c : Config) (epoch : Epoch) (rep : Report) :=
  charge N M c epoch rep.lo+1+charge N M c (Split.inserted c epoch rep.lo) rep.hi
def peak (c : Config) (epoch : Epoch) (rep : Report) :=
  extra c epoch rep.lo+extra c (Split.inserted c epoch rep.lo) rep.hi

theorem constant (cont : Continuation c post q q fb) (x : Leaf) (epoch : Epoch) :
    Split.inserted post epoch x=Split.inserted c epoch x ∧ keyTime post epoch x=keyTime c epoch x := by
  unfold Split.inserted keyTime
  rw [cont.point,cont.tag,cont.exponent];exact ⟨rfl,rfl⟩

theorem report_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Framed c m src.heap frame epoch fb q z a w) (valid : Checked c epoch z)
    (cursor : Cursor c w (.ptr j) src) (room : z.2.arity+2≤2*degree c.exponent)
    (rd : q.lookup j=some row)
    (keys : PairAt q fb c.tag (row 2) (row 3) (Key.named c.tag rep.lo) (Key.named c.tag rep.hi)) :
    ∃dst post b y a',pair.Runs src dst (duration N M c epoch rep) (src.size+peak c epoch rep) ∧
      Advanced c post m b epoch (next c epoch rep) fb q frame src dst (.ptr j) z y a' 2 := by
  obtain ⟨lo,hi,first,second,lower,upper⟩ := keys
  obtain ⟨s,mid,g,t,d,one,started⟩ :=
    endpoint_runs limit compareTime old valid cursor (by omega) 2 rd first lower
  have inside : t.2.arity<2*degree mid.exponent := by
    rw [started.resume.exponent]
    have := started.arity
    omega
  have key : SideAt fb mid.tag q hi (.key (Key.named mid.tag rep.hi)) := by
    rw [started.resume.tag];exact upper
  obtain ⟨v,post,b,y,a',two,after⟩ :=
    endpoint_runs limit compareTime started.state started.cache started.cursor inside 3 rd second key
  obtain ⟨same,bill⟩ := constant started.resume rep.hi (Split.inserted c epoch rep.lo)
  rw [same] at after
  have all_ := Routine.seq_runs (high 6) one two
  have size := one.output_size
  refine ⟨v,post,b,y,a',all_.mono ?_ ?_,after.state,after.cache,started.resume.trans after.resume,
    after.cursor,started.pins.trans after.pins,after.potential.trans started.potential,?_,
    started.descriptors.trans started.resume after.descriptors⟩
  · unfold duration charge budget;rw [bill]
  · unfold peak extra at *
    rw [bill];omega
  · have := started.arity
    have := after.arity
    omega

theorem body_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Framed c m src.heap frame epoch fb q z a w) (valid : Checked c epoch z)
    (cursor : Cursor c w (.ptr j) src) (room : z.2.arity+2≤2*degree c.exponent)
    (rd : q.lookup j=some row)
    (keys : PairAt q fb c.tag (row 2) (row 3) (Key.named c.tag rep.lo) (Key.named c.tag rep.hi)) :
    ∃dst post b y a',body.Runs src dst (duration N M c epoch rep+6) (src.size+peak c epoch rep) ∧
      Advanced c post m b epoch (next c epoch rep) fb q frame src dst (row 0) z y a' 2 := by
  obtain ⟨v,post,b,y,a',go,done⟩ := report_runs limit compareTime old valid cursor room rd keys
  have read := done.state.full.archive.reads _ _ (done.state.full.payload _ _ rd)
  obtain ⟨u,advance_,unchanged,cur⟩ := Renew.advance_runs (v:=v) done.cursor read rfl (fun _ => rfl)
  have all_ := Routine.seq_runs (high 6) go advance_
  refine ⟨u,post,b,y,a',all_.mono (by omega) (max_le le_rfl go.output_size),?_,done.cache,
    done.resume,?_,done.pins.trans ⟨unchanged.kept _ (by decide),unchanged.kept _ (by decide)⟩,
    done.potential,done.arity,by rw [unchanged.heap];exact done.descriptors⟩
  · rw [unchanged.heap,unchanged.kept _ (by decide)]
    exact done.state
  · rw [unchanged.kept _ (by decide)];exact cur
end Feed

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
