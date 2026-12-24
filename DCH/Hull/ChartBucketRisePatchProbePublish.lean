module

public import DCH.Hull.ChartBucketRisePatchProbeProgram
import Mathlib.Tactic

/-! Complete endpoint searches and any first root split, then commit the ownership and dirty repairs on the same physical rows with the original packet source. -/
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


namespace Probe
open ChildEdit.Ancestor (Fits)
variable {height : ℕ} {nodeX : Sentinels.Symbolic.Tree (height+1)}
variable {probe_ : Full}


local notation "δ" => Renew.high
local notation "fee" => ChildEdit.Ancestor.InPlacePort.fee
local notation "space_" => ChildEdit.Ancestor.InPlacePort.space


open ChildEdit.Ancestor.InPlacePort (transfer_fits)

variable {pre suffix suffix' : List Leaf} {ref_ : Config} {mid : Renew.Mem}
  {time time' amount amount' : ℕ} {cur cur' : Word}
  {packet reports : List Sentinels.Symbolic.Report}


variable {r₀ : Base}
open ChildEdit.Ancestor.InPlacePort (init_degree advance_degree)


def publish (onSplit : Local) := Routine.seq (lane 6) (program onSplit) (Feed.commit.bank width_)

structure Published (N M : ℕ) (c post : Config) (epoch : Epoch) (q frame : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Sentinels.Symbolic.Report) (m b : Fleet) (e : Extras)
    (before afterM : Renew.Mem) (time : ℕ) : Prop where
  trace : ∃mid g n k,Trail M ⟨c,epoch,ids,ticket,rs⟩ c post m g [] (endpoints rs)
      fb q frame before mid .nil n (8+rate N M*(Renew.keys c epoch rs).time) ∧
    ChildEdit.Ancestor.InPlacePort.Committed M post epoch q frame fb ids ticket rs g b e mid afterM k ∧ time=n+1+(9+k)
  root_ : afterM.reg (δ 1)=post.root
  degree_ : afterM.reg degreeSlot=before.reg degreeSlot
  edit : Endpoint (atExtra post e) b afterM.heap frame (Stream.actual post epoch ids ticket rs) fb q
    (afterM.reg (δ 2))
  resume : Buckets.Continuation c post q q fb
  retained : Retained c before.heap afterM.heap
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)
  paid : ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket rs,Split.Separated p.old →
    time+(atExtra post e).potential b (Stream.actual post epoch ids ticket rs)+clock M c p.past≤
      c.potential m epoch+rate N M*(Renew.keys c epoch rs).time+Renew.allowance M post epoch ids ticket rs+
      67+clock M c (past p (endpoints rs))

set_option maxRecDepth 4096 in
theorem publish_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Stream.Legal c epoch ids ticket rs)
    (old : Endpoint c m before.heap frame epoch fb q (before.reg (δ 2)))
    (root_ : before.reg (δ 1)=c.root)
    (gone : Packet.LineStack c q (before.reg (δ 3)) ids.reverse)
    (born : Stream.Input c q fb ticket (before.reg (δ 0)) rs)
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (allow : accepts c epoch ids ticket rs)
    (extra : Fin width_→Word) (onSplit : Local) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃post b e' time,
      (publish onSplit).Runs (before.extend extra) (t.extend e) time (before.size+time) ∧
      Published N M c post epoch q frame fb ids ticket rs m b e' before t time := by
  obtain ⟨mid,e,post,g,n,run,step⟩ :=
    program_runs limit compareTime large logical old root_ born degree_ allow extra onSplit
  have big : 256≤post.exponent := by rw [step.resume.exponent];exact large
  rw [←step.pins.lines] at gone
  rw [←step.pins.packet] at born
  have same := (Feed.same_keys step.resume epoch rs).1
  have ready : Endpoint post g mid.heap frame (Stream.inserted c epoch rs) fb q (mid.reg (δ 2)) :=
    step.state
  rw [←same] at ready
  obtain ⟨dst,b,e',k,last,done⟩ := ChildEdit.Ancestor.InPlacePort.commit_runs compareTime big ready step.cursor.root
    (step.resume.gone _ _ gone) (step.resume.born _ _ _ born) (step.resume.logical _ _ _ _ logical)
  have full := Routine.seq_runs (lane 6) run (Feed.commit.bank_runs e last)
  refine ⟨dst,e,post,b,e',_,full.peak_by_time,⟨mid,g,n,k,step,done,rfl⟩,done.root_,
    done.degree_.trans step.degree_,done.edit,step.resume,
    step.retained.trans step.resume done.retained,step.previous,?_⟩
  filter_upwards [step.paid] with η charged
  intro p sep
  have cost : n+post.potential g (Stream.inserted c epoch rs)+clock M c p.past≤
      c.potential m epoch+(8+rate N M*(Renew.keys c epoch rs).time)+
      clock M c (past p (endpoints rs)) := charged p sep
  have paid := done.applied.paid
  rw [same] at paid
  change n+1+(9+k)+post.potential b (Stream.actual post epoch ids ticket rs)+_≤_
  omega

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
