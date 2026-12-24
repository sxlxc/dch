module

public import DCH.Hull.ChartBucketRiseWorker
import Mathlib.Tactic

/-! The full-root miss starts with the endpoint found by descent. It
allocates the new terminal, computes the right count and executes the
split without an assumed splice cursor or prebuilt sibling. -/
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


def rightCount : Split.Log.Code := ops [.assignment (.arithmetic .sub 40 26 48)]
def miss : Local := .seq 62 (allocate.bank 16) (.seq 62 (rightCount.code 62) worker)

theorem rightCount_runs (e : Fin 16→Word)
    (arg : s.reg 40=.scalar ((z.2.arity+1:ℕ):ℝ))
    (degree_ : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (full : 2*degree c.exponent≤z.2.arity) :
    ∃e' : Fin 16→Word,(rightCount.code 62).Runs (s.extend e) (s.extend e') 2 s.size ∧
      (s.extend e').reg 48=.scalar ((z.2.arity+1-degree c.exponent:ℕ):ℝ) := by
  let n := z.2.arity+1-degree c.exponent
  let e' := Function.update e 1 (.scalar (n:ℝ))
  have bound : degree c.exponent≤z.2.arity+1 := by omega
  have eq : (s.extend e).put 48 (.scalar (n:ℝ))=s.extend e' := by
    refine congrArg₂ PointerMachine.Store.mk ?_ rfl
    funext j
    refine Fin.addCases (m:=47) (n:=16) (fun i => ?_) (fun i => ?_) j
    · have ne : Fin.castAdd 16 i≠48 := by
        intro h
        have val := congrArg Fin.val h
        change i.val=48 at val
        omega
      simp only [Function.update_of_ne ne,Store.extend,Fin.addCases_left]
    · by_cases same : i=1
      · subst i;rfl
      have ne : Fin.natAdd 47 i≠(48 : Fin 63) := by
        intro h
        have val := congrArg Fin.val h
        change 47+i.val=48 at val
        apply same
        ext
        change i.val=1
        omega
      simp only [Function.update_of_ne ne,Store.extend,Fin.addCases_right,e',Function.update_of_ne same]
  have exec : rightCount.exec (s.extend e)=some (s.extend e') := by
    rw [←eq]
    simp [rightCount,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
      show (s.extend e).reg 40=_ from (Flat.low s e 40).trans arg,
      show (s.extend e).reg 26=_ from (Flat.low s e 26).trans degree_,n,Nat.cast_sub bound]
  exact ⟨e',(rightCount.sound 62 exec).1.mono (by decide) le_rfl,rfl⟩

structure PreparedEvent (c post : Config) (m b : Fleet) (epoch : Epoch) (x : Leaf) (fb : Row)
    (source frame h : Rows 6) (dst : Split.Log.Mem) (ev : Sentinels.Symbolic.Event) : Prop where
  published : Published post b epoch x fb source frame dst ev
  mounted : ChildEdit.Mounted post b (mask dst.heap frame.keys) source (Split.staged post epoch x) fb
  cont : Continuation c post source source fb
  retained : Retained c h dst.heap
  potential : post.potential b epoch≤c.potential m epoch
  active : ∀i,post.active i → i<epoch.tree.fresh+3
  previous : ∀i,c.active i → post.active i ∧ post.page i=c.page i ∧
      post.registry.nodes.address (.head i)=c.registry.nodes.address (.head i)

theorem miss_runs (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word)
    (cached : Cached epoch.tree.extents 1 z) (full : 2*degree c.exponent≤z.2.arity)
    (pos : 0<degree c.exponent) (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (args : LocalInput c x z i s) (different : order c x 1 z≠.eq)
    (degree_ : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃dst P b' ev,miss.Runs (s.extend e) dst (price c epoch x+171) (s.size+11+cap c epoch x) ∧
      PreparedEvent c P m b' epoch x fb source frame s.heap dst ev := by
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
  obtain ⟨dst,P,b',ev,go,pub,mounted,next⟩ :=
    worker_runs st shield free ptr ((Flat.low t e' 26).trans count) amount pos full old.root_ cached
      fresh rfl different cont.exponent blank freeRoot (finite _ old.active) old.tab finite
  have whole := Routine.seq_runs 62 (allocate.bank_runs e run) (Routine.seq_runs 62 prep go)
  have same : reopen P ev.parent=P := by unfold reopen;rw [←pub.ptr]
  refine ⟨dst,P,b',ev,whole.mono ?_ ?_,pub,mounted,?_,?_,?_,?_,?_⟩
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

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
