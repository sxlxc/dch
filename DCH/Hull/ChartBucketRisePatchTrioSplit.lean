module

public import DCH.Hull.ChartBucketRisePatchTrioMiss
import Mathlib.Tactic

/-! A full root miss including its secondary split event, returning the machine state for the next arbitrary-height editor call. -/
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

theorem trio_finalized (made : PreparedEvent c post m b epoch x fb source frame h src ev)
    (usable : ChildEdit.Ancestor.Complete post b src.heap frame source (Split.staged post epoch x) fb (src.reg 1))
    (done : Split.Log.Returned post epoch x (frozen post b (mask src.heap frame.keys)) fb
      (src.reg 1) src.heap k b b') :
    ExecutedRoot c post b' epoch x fb source frame h k (src.reg 1) := by
  have pub := made.published
  obtain ⟨_,_,own_⟩ := recover pub.archive pub.stable pub.caller done
  obtain ⟨edge,t,ids,layout_,marks,tree_,cover⟩ := usable
  have next := finalize made done
  refine ⟨⟨next.caller,next.archive,next.stable,next.payload,next.keys,edge.transport own_.step,
    1,t,ids,layout_,marks,?_,cover⟩,next.cont,next.retained,next.previous⟩
  rw [←sameInserted made.cont]
  exact (tree_.renew (e':=post.extra) (out:=Split.inserted post epoch x) pub.archive own_.step
    (cover.housed tree_.ready.layers) pub.payload rfl).1

theorem trio_split_runs (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (clear : ∀i,marker own a.descriptor=some (.ptr i) → i∉source.keys)
    (active : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (cached : Cached epoch.tree.extents 1 z) (full : 2*degree c.exponent≤z.2.arity)
    (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (args : LocalInput c x z i s) (different : order c x 1 z≠.eq)
    (degree_ : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,fullMiss.Runs ((s.extend e).extend extra) t n (peak s.size c epoch x) ∧
      t.reg (slot_ 0)=P.root ∧ ExecutedRoot c P b' epoch x fb source frame s.heap t.heap (t.reg (slot_ 1)) ∧
      Charged M c P epoch x m b' n (price c epoch x+304) := by
  have pos : 0<degree c.exponent := Nat.lt_of_lt_of_le (by decide) (epoch_parameters large).1
  obtain ⟨dst,P,b,ev,run,made,ready_⟩ := trio_miss union dis old e clear active cached full pos finite input args different degree_
  have big : 256≤P.exponent := by rw [made.cont.exponent];exact large
  obtain ⟨t,b',k,go,root_,side_,done,paid⟩ :=
    process_runs compareTime big (current made.cont logical) made.published extra
  have both := Routine.seq_runs (slot_ 62) (miss.bank_runs extra run) go
  have wide := LeafPage.lift_archive made.published.archive (mask_keep _ _)
  have bound : P.space dst.heap b≤7*dst.size := space_le wide.index
  have mem := run.output_size
  have cells : Buckets.spare P=Buckets.spare c := by unfold Buckets.spare;rw [made.cont.exponent]
  refine ⟨t,P,b',k+(price c epoch x+242),both.mono (by omega) ?_,root_,?_,?_⟩
  · unfold peak;omega
  · rw [side_];exact trio_finalized made ready_ done
  · exact charge made paid large _
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
