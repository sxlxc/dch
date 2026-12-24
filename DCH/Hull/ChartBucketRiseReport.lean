module

public import DCH.Hull.ChartBucketRiseStage
import Mathlib.Tactic

/-! Publish one actual report with exactly one slot required before the
call. A split triggered by its high endpoint is included in the same
execution and in the same amortized cost statement. -/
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

local notation "ρ" => NavigationRoute.port
variable {before_ found : Full}

open Maintenance
open Sentinels.Symbolic (powers)
variable {xs : List Leaf} {rep : Sentinels.Symbolic.Report}

namespace Adapter
open Renew (Cursor)
open Feed (Pins)
variable {before afterM : Renew.Mem} {row : Batch.Cell}


def publish : Program := .seq (lane 6) stage (Feed.commit.bank width_)

structure Published (M : ℕ) (c post : Config) (epoch : Epoch) (q frame : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rep : Sentinels.Symbolic.Report) (m b : Fleet) (e : Extras)
    (before afterM : Renew.Mem) (time price : ℕ) : Prop where
  trace : ∃mid g n k,Staged M c post m g epoch fb q frame rep ids ticket before mid n price ∧
    Committed M post epoch q frame fb ids ticket [rep] g b e mid afterM k ∧ time=n+1+(9+k)
  root_ : afterM.reg (Renew.high 1)=post.root
  edit : Opened (atExtra post e) b afterM.heap frame (Stream.actual post epoch ids ticket [rep]) fb q
    (afterM.reg (Renew.high 2))
  resume : Continuation c post q q fb
  retained : Retained c before.heap afterM.heap
  paid : ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket [rep],Split.Separated p.old →
    time+(atExtra post e).potential b (Stream.actual post epoch ids ticket [rep])+clock M c p.past≤
      c.potential m epoch+price+Renew.allowance M post epoch ids ticket [rep]+59+clock M c (past p [rep.lo,rep.hi])

theorem publish_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent)
    (old : Framed c m before.heap frame epoch fb q z a (before.reg (Renew.high 2))) (valid : Checked c epoch z)
    (root_ : before.reg (Renew.high 1)=c.root)
    (gone : Packet.LineStack c q (before.reg (Renew.high 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (before.reg (Renew.high 0)) [rep])
    (logical : Stream.Legal c epoch ids ticket [rep]) (room : z.2.arity<2*degree c.exponent)
    (extra : Fin width_→Word) (degree_ : extra 0=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃post b e' time,
      publish.Runs (before.extend extra) (t.extend e) time
        (Feed.reserved c frame (capacity before.size c epoch rep) ids [rep]) ∧
      Published M c post epoch q frame fb ids ticket rep m b e' before t time (price N M c epoch rep) := by
  obtain ⟨mid,e,post,g,n,run,step⟩ := stage_runs limit compareTime large logical old valid root_ born room extra degree_
  have big : 256≤post.exponent := by rw [step.resume.exponent];exact large
  rw [←step.pins.lines] at gone
  rw [←step.pins.packet] at born
  obtain ⟨dst,b,e',k,last,done⟩ := commit_runs compareTime big step.opened step.root_
    (step.resume.gone _ _ gone) (step.resume.born _ _ _ born) (step.resume.logical _ _ _ _ logical)
  have all_ := Routine.seq_runs (lane 6) run (Feed.commit.bank_runs e last)
  refine ⟨dst,e,post,b,e',_,all_.mono le_rfl ?_,⟨mid,g,n,k,step,done,rfl⟩,done.root_,done.edit,step.resume,
    step.retained.trans step.resume done.retained,?_⟩
  · have size : mid.size≤capacity before.size c epoch rep := run.output_size
    unfold Feed.reserved Feed.allocation Buckets.spare
    rw [step.resume.exponent]
    omega
  · filter_upwards [step.paid] with η charge_
    intro p sep
    have := charge_ p sep
    have := done.applied.paid
    change n+1+(9+k)+post.potential b (Stream.actual post epoch ids ticket [rep])+_≤_
    omega

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
