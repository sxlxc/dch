module

public import DCH.Hull.ChartBucketRiseCharge
public import DCH.Hull.ChartBucketFitSpace
import Mathlib.Tactic

/-! The root-changing branch runs from the result of the actual endpoint
comparison through all page edits, historical bucket updates and cleanup. -/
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


def fullMiss : DeviceCode := .seq (slot_ 62) (miss.bank width_) process
def peak (size : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  7*(size+11+cap c epoch x)+3+Buckets.spare c

theorem fullMiss_runs (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (cached : Cached epoch.tree.extents 1 z) (full : 2*degree c.exponent≤z.2.arity)
    (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (args : LocalInput c x z i s) (different : order c x 1 z≠.eq)
    (degree_ : s.reg 26=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,fullMiss.Runs ((s.extend e).extend extra) t n (peak s.size c epoch x) ∧
      t.reg (slot_ 0)=P.root ∧ Finished c P b' epoch x fb source frame s.heap t.heap (t.reg (slot_ 1)) ∧
      Charged M c P epoch x m b' n (price c epoch x+304) := by
  have pos : 0<degree c.exponent := Nat.lt_of_lt_of_le (by decide) (epoch_parameters large).1
  obtain ⟨dst,P,b,ev,run,made⟩ := miss_runs union dis old e cached full pos finite input args different degree_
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
  · rw [side_];exact finalize made done
  · exact charge made paid large _

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
