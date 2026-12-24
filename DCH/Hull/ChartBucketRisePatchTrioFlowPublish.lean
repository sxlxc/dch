module

public import DCH.Hull.ChartBucketRisePatchTrioFlowStage
import Mathlib.Tactic

/-! Execute a publication starting with a physical root split. The split event, all remaining endpoint calls and the actual secondary writes share one time and space statement. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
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
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

open Split.Log (high)
variable {ev : Sentinels.Symbolic.Event} {N M : ℕ}

open Arena (clearedRows)
open Split.Log (estimate Raw)
variable {view : Rows 6}

variable {u' v' : Device} {e₀ : Fin width_→Word}

open Perturb Filter IntervalTree.BTree
variable {ticket : Point→ℕ} {ids : List ℕ} {rs : List Sentinels.Symbolic.Report} {η : ℝ}
local notation "ExecutedRoot" => ChildEdit.Ancestor.Executed


local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open ChildEdit.Ancestor.InPlacePort (degreeSlot)
namespace Adapter
open Renew (Cursor)
open Feed (Pins)
variable {before afterM : Renew.Mem} {row : Batch.Cell}

open Sentinels.Symbolic (endpoints)
open ChildEdit.Ancestor (Endpoint)
open ChildEdit.Ancestor.InPlacePort (Allows Current suffixBill suffixSize suffix_runs suffix_same bill)
variable {rep : Sentinels.Symbolic.Report}

def promotion (onSplit : Local) := Routine.seq (lane 6) (promoting onSplit) (Feed.commit.bank width_)

structure Promotion (N M : ℕ) (c post : Config) (epoch : Epoch) (q frame : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Sentinels.Symbolic.Report) (m b : Fleet) (e : Extras)
    (before afterM : Renew.Mem) (time : ℕ) : Prop where
  trace : ∃mid g n k,Promoted N M c post m g epoch fb q frame ids ticket rs before mid n ∧
    ChildEdit.Ancestor.InPlacePort.Committed M post epoch q frame fb ids ticket rs g b e mid afterM k ∧
    time=n+1+(9+k)
  root_ : afterM.reg (Renew.high 1)=post.root
  degree_ : afterM.reg degreeSlot=before.reg degreeSlot
  edit : Endpoint (atExtra post e) b afterM.heap frame (Stream.actual post epoch ids ticket rs) fb q
    (afterM.reg (Renew.high 2))
  resume : Buckets.Continuation c post q q fb
  retained : Retained c before.heap afterM.heap
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)
  paid : ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket rs,Split.Separated p.old →
    time+(atExtra post e).potential b (Stream.actual post epoch ids ticket rs)+clock M c p.past≤
      c.potential m epoch+bill N M c epoch rs+Renew.allowance M post epoch ids ticket rs+
      259+clock M c (past p (endpoints rs))

set_option maxRecDepth 4096 in
theorem promotion_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Stream.Legal c epoch ids ticket (rep::rs))
    (old : Framed c m before.heap frame epoch fb q z a (before.reg (Renew.high 2))) (valid : Checked c epoch z)
    (clear : ∀i,marker (mask before.heap frame.keys) a.descriptor=some (.ptr i) → i∉q.keys)
    (active : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (full : 2*degree c.exponent≤z.2.arity) (different : order c rep.lo 1 z≠.eq)
    (room : Allows c (Split.inserted c epoch rep.lo) (rep.hi::endpoints rs))
    (root_ : before.reg (Renew.high 1)=c.root)
    (born : Stream.Input c q fb ticket (before.reg (Renew.high 0)) (rep::rs))
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (extra : Fin width_→Word) (onSplit : Local)
    (gone : Packet.LineStack c q (before.reg (Renew.high 3)) ids.reverse) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃post b e' time,
      (promotion onSplit).Runs (before.extend extra) (t.extend e) time
        (Feed.reserved c frame (promotionSpace before.size c epoch rep rs) ids (rep::rs)) ∧
      Promotion N M c post epoch q frame fb ids ticket (rep::rs) m b e' before t time := by
  obtain ⟨mid,e,post,g,n,run,step⟩ := promoting_runs limit compareTime large logical old valid clear active
    full different room root_ born degree_ extra onSplit
  have big : 256≤post.exponent := by rw [step.resume.exponent];exact large
  rw [←step.pins.lines] at gone
  rw [←step.pins.packet] at born
  have same := (Feed.same_keys step.resume epoch (rep::rs)).1
  have edit := step.edit
  rw [←same] at edit
  obtain ⟨dst,b,e',k,last,done⟩ := ChildEdit.Ancestor.InPlacePort.commit_runs compareTime big edit step.cursor.root
    (step.resume.gone _ _ gone) (step.resume.born _ _ _ born) (step.resume.logical _ _ _ _ logical)
  have all_ := Routine.seq_runs (lane 6) run (Feed.commit.bank_runs e last)
  refine ⟨dst,e,post,b,e',_,all_.mono le_rfl ?_,⟨mid,g,n,k,step,done,rfl⟩,done.root_,
    done.degree_.trans step.degree_,done.edit,step.resume,step.retained.trans step.resume done.retained,step.previous,?_⟩
  · have size : mid.size≤promotionSpace before.size c epoch rep rs := run.output_size
    unfold Feed.reserved Feed.allocation Buckets.spare
    rw [step.resume.exponent];omega
  · filter_upwards [step.paid] with η charge_
    intro p sep
    have := charge_ p sep
    have paid := done.applied.paid
    rw [same] at paid
    change n+1+(9+k)+post.potential b (Stream.actual post epoch ids ticket (rep::rs))+_≤_
    omega

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
