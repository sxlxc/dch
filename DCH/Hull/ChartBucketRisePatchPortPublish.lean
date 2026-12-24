module

public import DCH.Hull.ChartBucketRisePatchPortTransaction
import Mathlib.Tactic

/-! Every report in one journal command passes through the physical editor before the secondary transaction. The output hierarchy is reusable. -/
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

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open Perturb Filter
namespace InPlacePort
open Renew (Cursor high)
open Feed (Pins)
local notation "κ" => Renew.low
local notation "ξ" => NavigationRoute.port

variable {N M : ℕ} {s₀ t₀ : Renew.Mem} {row : Batch.Cell}
    {s₁ t₁ : Renew.Mem} {cur : Word}

open Sentinels.Symbolic (endpoints)
variable {rs : List Sentinels.Symbolic.Report} {rep : Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {gone : List ℕ} {xs : List Leaf}

def publish (onSplit : Local) : Renew.Prog := .seq (high 6) (program onSplit) Feed.commit

def amount (N M : ℕ) (c : Config) (epoch : Epoch) (rs : List Sentinels.Symbolic.Report) (time : ℕ) :=
  bill N M c epoch rs+18+time

def capacity (c : Config) (epoch : Epoch) (frame : Rows 6) (size : ℕ) (ids : List ℕ)
    (rs : List Sentinels.Symbolic.Report) :=
  Feed.reserved c frame (size+growth c epoch rs) ids rs

structure Published (N M : ℕ) (c post : Config) (epoch : Epoch) (q frame : Rows 6) (fb : Row)
    (ids : List ℕ) (ticket : Point→ℕ) (rs : List Sentinels.Symbolic.Report) (m b : Fleet) (e : Extras)
    (src dst : Renew.Mem) (time : ℕ) : Prop where
  trace : ∃mid g,Progress c post m g epoch (Stream.inserted c epoch rs) fb q frame src mid .nil ∧
    Committed M post epoch q frame fb ids ticket rs g b e mid dst time
  root_ : dst.reg (high 1)=post.root
  degree_ : dst.reg degreeSlot=src.reg degreeSlot
  edit : Endpoint (atExtra post e) b dst.heap frame (Stream.actual post epoch ids ticket rs) fb q (dst.reg (high 2))
  descriptors : Retained c src.heap dst.heap
  resume : Buckets.Continuation c post q q fb
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)
  paid : amount N M c epoch rs time+(atExtra post e).potential b (Stream.actual post epoch ids ticket rs)≤
    c.potential m epoch+Renew.allowance M post epoch ids ticket rs+bill N M c epoch rs+67

theorem publish_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent)
    (old : Endpoint c m s₁.heap frame epoch fb q (s₁.reg (high 2)))
    (root_ : s₁.reg (high 1)=c.root)
    (lines : Packet.LineStack c q (s₁.reg (high 3)) gone.reverse)
    (born : Stream.Input c q fb ticket (s₁.reg (high 0)) rs)
    (logical : Stream.Legal c epoch gone ticket rs)
    (room : Allows c epoch (endpoints rs))
    (degree_ : s₁.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ)) (onSplit : Local) :
    ∃dst post b e time,(publish onSplit).Runs s₁ dst (amount N M c epoch rs time)
        (capacity c epoch frame s₁.size gone rs) ∧
      Published N M c post epoch q frame fb gone ticket rs m b e s₁ dst time := by
  have positive : 0<degree c.exponent := Nat.lt_of_lt_of_le (by decide) (epoch_parameters large).1
  obtain ⟨mid,post,g,run,step⟩ := program_runs limit compareTime old root_ (Current.initial large logical)
    born room degree_ positive onSplit
  have big : 256≤post.exponent := by rw [step.resume.exponent];exact large
  rw [←step.pins.lines] at lines
  rw [←step.pins.packet] at born
  have same := (Feed.same_keys step.resume epoch rs).1
  have state := step.state
  rw [←same] at state
  obtain ⟨dst,b,e,time,last,done⟩ := commit_runs compareTime big state step.cursor.root
    (step.resume.gone _ _ lines) (step.resume.born _ _ _ born) (step.resume.logical _ _ _ _ logical)
  have all_ := Routine.seq_runs (high 6) run last
  refine ⟨dst,post,b,e,time,all_.mono (by unfold amount;omega) ?_,⟨mid,g,step,done⟩,done.root_,
    done.degree_.trans step.degree_,done.edit,step.descriptors.trans step.resume done.retained,
    step.resume,step.previous,?_⟩
  · have size := run.output_size
    unfold capacity Feed.reserved Feed.allocation Buckets.spare
    rw [step.resume.exponent];omega
  · have paid := done.applied.paid
    rw [same] at paid
    have assets := step.assets
    change _+post.potential b (Stream.actual post epoch gone ticket rs)≤_
    unfold amount;omega

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
