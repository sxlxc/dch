module

public import DCH.Hull.ChartBucketRiseCommit
public import DCH.Hull.ChartBucketFitDuo
import Mathlib.Tactic

/-! A single physical report whose second endpoint can trigger a root
split. The endpoint proof uses the entry plan for both insertions. -/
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


def stage : Program := .seq (lane 6) ((Renew.begin_.code (Renew.high 6)).bank width_)
    (.seq (lane 6) ((Feed.search 2).bank width_) (call 3))

def highCharge (N M : ℕ) (c : Config) (epoch : Epoch) (rep : Sentinels.Symbolic.Report) :=
  fee N M c (Split.inserted c epoch rep.lo) rep.hi

def price (N M : ℕ) (c : Config) (epoch : Epoch) (rep : Sentinels.Symbolic.Report) :=
  9+Feed.charge N M c epoch rep.lo+highCharge N M c epoch rep

def capacity (size : ℕ) (c : Config) (epoch : Epoch) (rep : Sentinels.Symbolic.Report) :=
  peak (size+Feed.extra c epoch rep.lo) c (Split.inserted c epoch rep.lo) rep.hi

structure Staged (M : ℕ) (c post : Config) (m b : Fleet) (epoch : Epoch) (fb : Row)
    (q frame : Rows 6) (rep : Sentinels.Symbolic.Report) (ids : List ℕ) (ticket : Point→ℕ)
    (before afterM : Renew.Mem) (time bill : ℕ) : Prop where
  opened : Opened post b afterM.heap frame (Stream.inserted post epoch [rep]) fb q (afterM.reg (Renew.high 2))
  resume : Continuation c post q q fb
  root_ : afterM.reg (Renew.high 1)=post.root
  pins : Pins before afterM
  retained : Retained c before.heap afterM.heap
  paid : ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket [rep],Split.Separated p.old →
    time+post.potential b (Stream.inserted post epoch [rep])+clock M c p.past≤
      c.potential m epoch+bill+clock M c (past p [rep.lo,rep.hi])

theorem chargeStage (lo hi : ℕ)
    (ordinary : post.potential b (Split.inserted c epoch rep.lo)≤c.potential m epoch)
    (paid : Paid M c post P epoch [rep.lo] rep.hi b b' ids ticket [rep] n hi)
    (cont : Continuation c P q q fb) :
    ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket [rep],Split.Separated p.old →
    (7+1+(lo+1+n))+P.potential b' (Stream.inserted P epoch [rep])+clock M c p.past≤
      c.potential m epoch+(9+lo+hi)+clock M c (past p [rep.lo,rep.hi]) := by
  filter_upwards [paid] with η cost
  intro p sep
  have more : clock M c p.past≤clock M c (past p [rep.lo]) := by
    change clock M c p.past≤clock M c (rep.lo.value c.tag η::p.past)
    unfold clock;rw [unitsHistory,add_mul]
    exact Nat.le_add_left ..
  have same := (Feed.same_keys cont epoch [rep]).1
  rw [same]
  have bill : n+P.potential b' (Stream.inserted c epoch [rep])+clock M c (past p [rep.lo])≤
      post.potential b (Split.inserted c epoch rep.lo)+hi+clock M c (past p [rep.lo,rep.hi]) := cost p sep
  omega

theorem stage_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Stream.Legal c epoch ids ticket [rep])
    (old : Framed c m before.heap frame epoch fb q z a (before.reg (Renew.high 2))) (valid : Checked c epoch z)
    (root_ : before.reg (Renew.high 1)=c.root)
    (born : Stream.Input c q fb ticket (before.reg (Renew.high 0)) [rep])
    (room : z.2.arity<2*degree c.exponent)
    (extra : Fin width_→Word) (degree_ : extra 0=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' time,
      stage.Runs (before.extend extra) (t.extend e) time (capacity before.size c epoch rep) ∧
      Staged M c P m b' epoch fb q frame rep ids ticket before t time (price N M c epoch rep) := by
  obtain ⟨u,init,same,cursor⟩ := Renew.init before root_
  obtain ⟨j,row,ptr,rd,⟨l,r,one,two,key₁,key₂⟩,_,_⟩ := born
  rw [ptr] at cursor
  have here : Framed c m u.heap frame epoch fb q z a (before.reg (Renew.high 2)) := by rw [same.heap];exact old
  obtain ⟨v,post,b,y,a',first,lo⟩ := Feed.endpoint_runs limit compareTime here valid cursor room 2 rd one key₁
  obtain ⟨t,e,P,b',n,go,root,kept,done,paid⟩ :=
    call_runs (xs:=[rep.lo]) limit compareTime large logical lo.state lo.cache lo.resume lo.cursor
      3 rd two extra key₂ degree_
  have all_ := Routine.seq_runs (lane 6) ((Renew.begin_.code (Renew.high 6)).bank_runs extra init)
    (Routine.seq_runs (lane 6) ((Feed.search 2).bank_runs extra first) go)
  have cont := lo.resume.trans done.cont
  have use : u.size=before.size := congrArg (fun h => h.keys.card) same.heap
  have sz := first.output_size
  have pin_ : Pins before u := ⟨same.kept 0 (by decide),same.kept 3 (by decide)⟩
  refine ⟨t,e,P,b',_,all_.mono le_rfl ?_,?_,cont,root,pin_.trans (lo.pins.trans kept),?_,
    chargeStage _ _ lo.potential paid cont⟩
  · change max before.size (max (u.size+Feed.extra c epoch rep.lo) (peak v.size c _ _))≤_
    change v.size≤u.size+Feed.extra c epoch rep.lo at sz
    unfold capacity peak
    change max _ (max _ (7*(v.size+11+cap c (Split.inserted c epoch rep.lo) rep.hi)+3+Buckets.spare c))≤_
    omega
  · have finish := opening done
    have end_ : Stream.inserted P epoch [rep]=Split.inserted post (interim c epoch [rep.lo]) rep.hi := by
      rw [(Feed.same_keys cont epoch [rep]).1,sameInserted lo.resume];rfl
    rw [end_];exact finish
  · rw [←same.heap]
    exact lo.descriptors.trans lo.resume done.retained

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
