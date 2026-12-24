module

public import DCH.Hull.ChartBucketRisePatchTrioFlowCost
import Mathlib.Tactic

/-! The root-splitting endpoint and the rest of the batch execute without a supplied intermediate heap or a prebuilt split record. -/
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

structure Promoted (N M : ℕ) (c post : Config) (m b : Fleet) (epoch : Epoch) (fb : Row)
    (q frame : Rows 6) (ids : List ℕ) (ticket : Point→ℕ) (rs : List Sentinels.Symbolic.Report)
    (before afterM : Renew.Mem) (time : ℕ) : Prop where
  edit : Endpoint post b afterM.heap frame (Stream.inserted c epoch rs) fb q (afterM.reg (Renew.high 2))
  resume : Buckets.Continuation c post q q fb
  cursor : Cursor post (afterM.reg (Renew.high 2)) .nil afterM
  pins : Pins before afterM
  degree_ : afterM.reg degreeSlot=before.reg degreeSlot
  retained : Retained c before.heap afterM.heap
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)
  paid : ∀ᶠ η in PositiveLimit,∀p : Stream.Plan c epoch η ids ticket rs,Split.Separated p.old →
      time+post.potential b (Stream.inserted c epoch rs)+clock M c p.past≤
        c.potential m epoch+bill N M c epoch rs+200+clock M c (past p (endpoints rs))

set_option maxRecDepth 4096 in
theorem promoting_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Stream.Legal c epoch ids ticket (rep::rs))
    (old : Framed c m before.heap frame epoch fb q z a (before.reg (Renew.high 2))) (valid : Checked c epoch z)
    (clear : ∀i,marker (mask before.heap frame.keys) a.descriptor=some (.ptr i) → i∉q.keys)
    (active : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (full : 2*degree c.exponent≤z.2.arity) (different : order c rep.lo 1 z≠.eq)
    (room : Allows c (Split.inserted c epoch rep.lo) (rep.hi::endpoints rs))
    (root_ : before.reg (Renew.high 1)=c.root)
    (born : Stream.Input c q fb ticket (before.reg (Renew.high 0)) (rep::rs))
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (extra : Fin width_→Word) (onSplit : Local) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,(promoting onSplit).Runs
      (before.extend extra) (t.extend e) n (promotionSpace before.size c epoch rep rs) ∧
      Promoted N M c P m b' epoch fb q frame ids ticket (rep::rs) before t n := by
  obtain ⟨u,init_,same,cursor⟩ := Renew.init before root_
  obtain ⟨j,row,ptr,rd,⟨l,r,one,two,key₁,key₂⟩,_,tail⟩ := born
  rw [ptr] at cursor
  have here : Framed c m u.heap frame epoch fb q z a (before.reg (Renew.high 2)) := by rw [same.heap];exact old
  have safe : ∀i,marker (mask u.heap frame.keys) a.descriptor=some (.ptr i) → i∉q.keys :=
    by rw [same.heap];exact clear
  have d := ChildEdit.Ancestor.InPlacePort.init_degree init_
  obtain ⟨v,e,post,b,n,step,after,pins,saved,first,billed⟩ := promote_runs limit compareTime large
    (start logical) here valid safe active full different cursor 2 rd one extra key₁ (d.trans degree_)
  have current_ := ((Current.initial large logical).more rep.lo).transfer first.cont
  have hi : SideAt fb post.tag q r (.key (Key.named post.tag rep.hi)) := by rw [first.cont.tag];exact key₂
  have deg : v.reg degreeSlot=.scalar ((degree post.exponent:ℕ):ℝ) := by
    rw [first.cont.exponent,saved,d,degree_]
  have pos : 0<degree post.exponent := by
    rw [first.cont.exponent]
    exact Nat.lt_of_lt_of_le (by decide) (epoch_parameters large).1
  obtain ⟨t,P,b',go,fin⟩ := suffix_runs limit compareTime first.endpoint after current_ rd two hi
    (first.cont.born _ _ _ tail) (room.transfer first.cont) deg pos onSplit
  obtain ⟨time,space,answer⟩ := suffix_same first.cont N M rep.hi rs (Split.inserted c epoch rep.lo)
  rw [answer] at fin
  rw [time,space] at go
  have run := Routine.seq_runs (lane 6) ((Renew.begin_.code (Renew.high 6)).bank_runs extra init_)
    (Routine.seq_runs (lane 6) step ((ChildEdit.Ancestor.InPlacePort.suffix onSplit).bank_runs e go))
  have use : u.size=before.size := congrArg (fun h => h.keys.card) same.heap
  have size : v.size≤peak u.size c epoch rep.lo := step.output_size
  have pin_ : Pins before u := ⟨same.kept 0 (by decide),same.kept 3 (by decide)⟩
  refine ⟨t,e,P,b',_,run.mono le_rfl ?_,fin.state,first.cont.trans fin.resume,fin.cursor,
    pin_.trans (pins.trans fin.pins),fin.degree_.trans (saved.trans d),?_,?_,
    promoted_paid (N:=N) fb large billed fin.assets ids ticket⟩
  · unfold promotionSpace
    have low : before.size≤peak before.size c epoch rep.lo := by unfold peak;omega
    rw [use] at size ⊢;omega
  · rw [←same.heap]
    exact first.retained.trans first.cont fin.descriptors
  · intro i live
    obtain ⟨mid,old,prev⟩ := first.previous _ live
    obtain ⟨now,here,ptr⟩ := fin.previous _ mid
    exact ⟨now,here.trans old,ptr.trans prev⟩

end Adapter

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
