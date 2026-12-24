module

public import DCH.Hull.ChartBucketFitCommit
public import DCH.Hull.ChartBucketFitLoop
import Mathlib.Tactic

/-! Insert every endpoint from its actual report row, retire the old
handles, then publish the new line cells. The transaction returns a
hierarchy equipped to execute the next batch. -/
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


structure Staged (c post : Config) (m b : Fleet) (epoch : Epoch) (fb : Row)
    (q frame : Rows 6) (rs : List Report) (src dst : Renew.Mem) (y : Parent) (a : Layout) : Prop where
  state : Framed post b dst.heap frame (Stream.inserted post epoch rs) fb q y a (dst.reg (high 2))
  cache : Checked post (Stream.inserted post epoch rs) y
  resume : Continuation c post q q fb
  root : dst.reg (high 1)=post.root
  pins : Pins src dst
  potential : post.potential b (Stream.inserted post epoch rs)≤c.potential m epoch
  descriptors : Retained c src.heap dst.heap

theorem Advanced.staged {y n} (step : Advanced c post m b epoch (Stream.inserted c epoch rs)
    fb q frame src dst .nil z y a n) :
    Staged c post m b epoch fb q frame rs src dst y a := by
  have eq := (same_keys step.resume epoch rs).1
  exact ⟨by rw [eq];exact step.state,by rw [eq];exact step.cache,step.resume,step.cursor.root,
    step.pins,by rw [eq];exact step.potential,step.descriptors⟩

structure Published (M : ℕ) (c post : Config) (epoch : Epoch) (q frame : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Report) (m b : Fleet) (e : Extras)
    (src dst : Renew.Mem) (z : Parent) (a : Layout) (time fee : ℕ) : Prop where
  trace : ∃mid g,Staged c post m g epoch fb q frame rs src mid z a ∧
    Committed M post epoch q frame fb ids ticket rs g b e mid dst z a time
  root : dst.reg (high 1)=post.root
  keep : Preserves frame dst.heap
  descriptors : Retained c src.heap dst.heap
  edit : Ready (atExtra post e) b (mask dst.heap frame.keys) (Stream.actual post epoch ids ticket rs) fb q z a (dst.reg (high 2))
  cache : Checked (atExtra post e) (Stream.actual post epoch ids ticket rs) z
  resume : Continuation c post q q fb
  paid : fee+10+time+(atExtra post e).potential b (Stream.actual post epoch ids ticket rs)≤
    c.potential m epoch+Renew.allowance M post epoch ids ticket rs+fee+59

theorem finish_runs {action : Renew.Prog} {fee capacity : ℕ} {mid : Renew.Mem} {g : Fleet}
    (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (run : action.Runs src mid fee capacity)
    (step : Staged c post m g epoch fb q frame rs src mid z a)
    (gone : Packet.LineStack c q (src.reg (high 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (src.reg (high 0)) rs)
    (logical : Stream.Legal c epoch ids ticket rs) :
    ∃dst b e time,(Routine.seq (high 6) action commit).Runs src dst
        (fee+10+time) (reserved c frame capacity ids rs) ∧
      Published M c post epoch q frame fb ids ticket rs m b e src dst z a time fee := by
  rw [←step.pins.lines] at gone
  rw [←step.pins.packet] at born
  have sized : 256≤post.exponent := step.resume.exponent.symm ▸ large
  obtain ⟨dst,b,e,time,last,done⟩ := commit_runs compareTime sized mid step.state step.cache
    step.root (step.resume.gone _ _ gone) (step.resume.born _ _ _ born) (step.resume.logical _ _ _ _ logical)
  have all_ := Routine.seq_runs (high 6) run last
  refine ⟨dst,b,e,time,all_.mono (by omega) ?_,⟨mid,g,step,done⟩,done.root,done.edit.keeps,
    step.descriptors.trans step.resume done.descriptors,done.edit.edit,done.cache,step.resume,?_⟩
  · have := run.output_size
    unfold reserved allocation spare
    rw [step.resume.exponent]
    omega
  · have := done.applied.paid
    have := step.potential
    change _+post.potential b (Stream.actual post epoch ids ticket rs)≤_
    omega

def publish : Renew.Prog := .seq (high 6) program commit

theorem publish_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (src : Renew.Mem)
    (old : Framed c m src.heap frame epoch fb q z a (src.reg (high 2))) (valid : Checked c epoch z)
    (root : src.reg (high 1)=c.root)
    (gone : Packet.LineStack c q (src.reg (high 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (src.reg (high 0)) rs)
    (logical : Stream.Legal c epoch ids ticket rs)
    (room : z.2.arity+2*rs.length≤2*degree c.exponent) :
    ∃dst post b e time y a',publish.Runs src dst (work N M c epoch rs+18+time)
        (reserved c frame (src.size+growth c epoch rs) ids rs) ∧
      Published M c post epoch q frame fb ids ticket rs m b e src dst y a' time (work N M c epoch rs+8) ∧
      y.2.arity≤z.2.arity+2*rs.length := by
  obtain ⟨v,post,g,y,a',run,step⟩ := program_runs limit compareTime src old valid root born room
  obtain ⟨dst,b,e,time,all_,done⟩ := finish_runs compareTime large run step.staged gone born logical
  exact ⟨dst,post,b,e,time,y,a',all_,done,step.arity⟩

end Feed

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
