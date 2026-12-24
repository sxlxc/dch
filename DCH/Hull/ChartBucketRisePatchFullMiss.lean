module

public import DCH.Hull.ChartBucketRisePatchSlideTree
import Mathlib.Tactic

/-! From allocation to the split-event consumer, the result of this very execution is usable by the next call. -/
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




def EditableAt (c : Config) (m : Fleet) (h frame source : Rows 6) (epoch : Epoch) (fb : Row) :=
  ∃height t ids layout_,ChildEdit.Ancestor.Accessible c m (mask h frame.keys) source epoch fb height t ids layout_

theorem miss_access (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word)
    (cached : Cached epoch.tree.extents 1 z) (full : 2*degree c.exponent≤z.2.arity)
    (pos : 0<degree c.exponent) (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (args : LocalInput c x z i s) (different : order c x 1 z≠.eq)
    (degree_ : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃dst P b' ev,miss.Runs (s.extend e) dst (price c epoch x+171) (s.size+11+cap c epoch x) ∧
      PreparedEvent c P m b' epoch x fb source frame s.heap dst ev ∧
      EditableAt P b' dst.heap frame source (Split.staged P epoch x) fb := by
  have wide := old.attach (k:=s.heap) (by rw [union];exact First.retain _ _)
  obtain ⟨n,seat⟩ := wide.seat x
  have unused : ¬c.active (epoch.tree.fresh+1) := fun hi => by have := finite _ hi;omega
  obtain ⟨t,post,b,q',run,made⟩ := allocate_runs s wide.archive unused seat (input.mono wide.payload)
    args.query args.page args.sign args.zero
  have count := (made.saved 26 (by decide) (by decide)).trans degree_
  have arity := (made.saved 40 (by decide) (by decide)).trans args.arity
  obtain ⟨e',prep,amount⟩ := rightCount_runs (s:=t) e arity count full
  obtain ⟨r,st,shield,free⟩ := stage_framed union dis old made unused input e'
  have ptr := (Flat.low t e' 45).trans ((made.saved 45 (by decide) (by decide)).trans args.head)
  have fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1 := fun eq => unused (eq ▸ seat.live)
  obtain ⟨_,_,leaf,_,_⟩ := made.fresh
  have cont := First.continuation leaf
  have blank : ¬post.active (epoch.tree.fresh+2) := by
    intro hit
    rcases (st.g.active _).mp hit with eq|mem
    · omega
    · have := finite _ mem;omega
  have freeRoot : ¬post.active epoch.tree.fresh := by
    intro hit
    rcases (st.g.active _).mp hit with eq|mem
    · omega
    · exact Nat.lt_irrefl _ (finite _ mem)
  obtain ⟨dst,P,b',ev,go,pub,mounted,available_,next⟩ :=
    ChildEdit.Ancestor.worker_seed_runs st shield free ptr ((Flat.low t e' 26).trans count) amount pos full old.root_ cached
      fresh rfl different cont.exponent blank freeRoot (finite _ old.active) old.tab finite
  have whole := Routine.seq_runs 62 (allocate.bank_runs e run) (Routine.seq_runs 62 prep go)
  have same : reopen P ev.parent=P := by unfold reopen;rw [←pub.ptr]
  refine ⟨dst,P,b',ev,whole.mono ?_ ?_,⟨pub,mounted,?_,?_,?_,?_,?_⟩,1,available_⟩
  · omega
  · have small := run.output_size
    rw [show (t.extend e').size=t.size from rfl]
    omega
  · have stutter : Continuation post P q' q' fb := by
      have recast : reopen P ev.parent=P := same
      rw [←recast]
      exact resume next.cont (fun _ _ rd => rd)
    have final_ := resume (h:=source) (k:=source) (root:=ev.parent) (cont.trans stutter) (fun _ _ rd => rd)
    rw [same] at final_
    exact final_
  · exact (Retained.of_kept wide.archive.index made.before).trans cont next.retained
  · apply next.potential.trans
    exact Nat.le_of_add_le_add_left (leaf.cost.trans_eq (Nat.add_comm ..))
  · intro j hj
    rcases next.active _ hj with hit|eq|eq
    · rcases (st.g.active _).mp hit with eq|mem
      · omega
      · have := finite _ mem;omega
    · omega
    · omega
  · intro j hj
    obtain ⟨live,address,back⟩ := next.previous _ ((st.g.active _).mpr (Or.inr hj))
    exact ⟨live,address.trans (st.g.address _ hj),back.trans (st.g.back _ hj)⟩



theorem finalized_access (made : PreparedEvent c post m b epoch x fb source frame h src ev)
    (usable : EditableAt post b src.heap frame source (Split.staged post epoch x) fb)
    (done : Split.Log.Returned post epoch x (frozen post b (mask src.heap frame.keys)) fb
      (src.reg 1) src.heap k b b') :
    EditableAt post b' k frame source (Split.inserted c epoch x) fb := by
  have pub := made.published
  obtain ⟨_,_,own_⟩ := recover pub.archive pub.stable pub.caller done
  obtain ⟨height,t,ids,layout_,active⟩ := usable
  rw [←sameInserted made.cont]
  exact ⟨height,t,ids,layout_,active.renew (e':=post.extra) (out:=Split.inserted post epoch x)
    pub.archive pub.payload own_.step rfl⟩

theorem fullMiss_access (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (cached : Cached epoch.tree.extents 1 z) (full : 2*degree c.exponent≤z.2.arity)
    (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (args : LocalInput c x z i s) (different : order c x 1 z≠.eq)
    (degree_ : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,fullMiss.Runs ((s.extend e).extend extra) t n (peak s.size c epoch x) ∧
      t.reg (slot_ 0)=P.root ∧ Finished c P b' epoch x fb source frame s.heap t.heap (t.reg (slot_ 1)) ∧
      Charged M c P epoch x m b' n (price c epoch x+304) ∧
      EditableAt P b' t.heap frame source (Split.inserted c epoch x) fb := by
  have pos : 0<degree c.exponent := Nat.lt_of_lt_of_le (by decide) (epoch_parameters large).1
  obtain ⟨dst,P,b,ev,run,made,ready_⟩ := miss_access union dis old e cached full pos finite input args different degree_
  have big : 256≤P.exponent := by rw [made.cont.exponent];exact large
  obtain ⟨t,b',k,go,root_,side_,done,paid⟩ :=
    process_runs compareTime big (current made.cont logical) made.published extra
  have both := Routine.seq_runs (slot_ 62) (miss.bank_runs extra run) go
  have wide := LeafPage.lift_archive made.published.archive (mask_keep _ _)
  have bound : P.space dst.heap b≤7*dst.size := space_le wide.index
  have mem := run.output_size
  have cells : Buckets.spare P=Buckets.spare c := by unfold Buckets.spare;rw [made.cont.exponent]
  refine ⟨t,P,b',k+(price c epoch x+242),both.mono (by omega) ?_,root_,?_,?_,?_⟩
  · unfold peak;omega
  · rw [side_];exact finalize made done
  · exact charge made paid large _
  · exact finalized_access made ready_ done


end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
