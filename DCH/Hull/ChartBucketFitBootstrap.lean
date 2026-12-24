module

public import DCH.Hull.ChartBucketFitCreate
import Mathlib.Tactic

/-! Bootstrap the first complete batch directly from an empty chart,
then expose the same editable and checked state as on a later call. -/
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

variable {own frame : Rows 6} {N M : ℕ} {src dst : Renew.Mem} {rep : Report} {rs : List Report}
    {row : Batch.Cell} {ticket : Point→ℕ} {ids : List ℕ} {cur : Word}


def initial : Renew.Prog := .seq (high 6) construct (.seq (high 6) skipFirst loop)
def bootstrap : Renew.Prog := .seq (high 6) initial commit

theorem initial_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (src : Renew.Mem) (union : src.heap=own ∪ frame)
    (dis : own.Disjoint frame) (old : Archive c own m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch ids ticket (rep::rs))
    (born : Stream.Input c q fb ticket (src.reg (high 0)) (rep::rs))
    (room : 2*(rep::rs).length≤2*degree c.exponent) :
    ∃dst post b y a,initial.Runs src dst (work N M c epoch (rep::rs)+41450)
        (src.size+86+growth c epoch (rep::rs)) ∧
      Staged c post m b epoch fb q frame (rep::rs) src dst y a ∧ y.2.arity≤2*(rep::rs).length := by
  obtain ⟨s,mid,g,d,first,stage⟩ := construct_runs src union dis old empty blank logical born
  obtain ⟨j,row,arg,rd,_,_,tail⟩ := born
  have start := stage.pins.packet.trans arg
  obtain ⟨u,skip,step⟩ := skip_runs s stage.state stage.cache stage.root start rd
  have space : (initialRoot epoch rep).2.arity+2*rs.length≤2*degree mid.exponent := by
    rw [stage.resume.exponent]
    change 2+_≤_
    rw [List.length_cons] at room
    omega
  obtain ⟨v,post,b,y,a,last,fin⟩ := loop_runs limit compareTime u step.state step.cache step.cursor
    (stage.resume.born _ _ _ tail) space
  have all_ := Routine.seq_runs (high 6) first (Routine.seq_runs (high 6) skip last)
  have eq : Stream.inserted post epoch (rep::rs)=
      Stream.inserted mid (Stream.inserted mid epoch [rep]) rs :=
    (same_keys fin.resume epoch (rep::rs)).1
  have bound := account N M mid epoch rep rs
  have clocks := (same_keys stage.resume epoch (rep::rs)).2
  refine ⟨v,post,b,y,a,all_.mono ?_ ?_,⟨?_,?_,stage.resume.trans fin.resume,fin.cursor.root,
    (stage.pins.trans step.pins).trans fin.pins,?_,
      stage.descriptors.trans stage.resume (step.descriptors.trans step.resume fin.descriptors)⟩,?_⟩
  · change 41435+1+(13+1+work N M mid (next mid epoch rep) rs)≤_
    unfold work at *
    rw [clocks] at bound
    omega
  · have size1 := first.output_size
    have size2 := skip.output_size
    change max _ (max _ (u.size+growth mid (next mid epoch rep) rs))≤_
    unfold growth at *
    rw [clocks] at bound
    omega
  · rw [eq];exact fin.state
  · rw [eq];exact fin.cache
  · rw [eq];exact fin.potential.trans stage.potential
  · have arity : y.2.arity≤2+2*rs.length := fin.arity
    rw [List.length_cons];omega

theorem bootstrap_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (src : Renew.Mem) (union : src.heap=own ∪ frame)
    (dis : own.Disjoint frame) (old : Archive c own m epoch q fb)
    (empty : epoch.tree.root=.empty) (blank : c.pages=∅)
    (gone : Packet.LineStack c q (src.reg (high 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (src.reg (high 0)) (rep::rs))
    (logical : Stream.Legal c epoch ids ticket (rep::rs))
    (room : 2*(rep::rs).length≤2*degree c.exponent) :
    ∃dst post b e time y a,bootstrap.Runs src dst (work N M c epoch (rep::rs)+41460+time)
        (reserved c frame (src.size+86+growth c epoch (rep::rs)) ids (rep::rs)) ∧
      Published M c post epoch q frame fb ids ticket (rep::rs) m b e src dst y a time
        (work N M c epoch (rep::rs)+41450) ∧ y.2.arity≤2*(rep::rs).length := by
  obtain ⟨v,post,g,y,a,run,step,count⟩ := initial_runs limit compareTime src union dis old empty blank logical born room
  obtain ⟨dst,b,e,time,all_,done⟩ := finish_runs compareTime large run step gone born logical
  exact ⟨dst,post,b,e,time,y,a,all_,done,count⟩

end Feed

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
