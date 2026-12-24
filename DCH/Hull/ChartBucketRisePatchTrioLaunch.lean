module

public import DCH.Hull.ChartBucketRisePatchTrioSplit
import Mathlib.Tactic

/-! Root promotion from the original lookup registers, with no staged search, comparison or event supplied by the caller. -/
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

private theorem branchCost (n f : ℕ) :
    (4+1+(n+1+1))+(f+304)≤n+(f+311) := by omega

theorem trio_local (compareTime : NavigationCompare.clock=M) (large : 256≤c.exponent)
    (logical : Packet.Current c epoch) (union : s.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (clear : ∀i,marker own a.descriptor=some (.ptr i) → i∉source.keys)
    (active : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (full : 2*degree c.exponent≤z.2.arity) (different : order c x 1 z≠.eq)
    (cached : Cached epoch.tree.extents 1 z) (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (args : LocalInput c x z i s)
    (degree_ : e 15=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,localEdit.Runs ((s.extend e).extend extra) t n (peak s.size c epoch x) ∧
      t.reg (slot_ 0)=P.root ∧ ExecutedRoot c P b' epoch x fb source frame s.heap t.heap (t.reg (slot_ 1)) ∧
      Charged M c P epoch x m b' n (price c epoch x+311) := by
  have first : s.size≤peak s.size c epoch x := by unfold peak;omega
  obtain ⟨u,e',load,heap,prepared,d,d₂⟩ := setup e args degree_
  obtain ⟨hit,capacityTest⟩ := tests e' extra prepared d₂
  rw [decide_eq_false_iff_not.mpr different] at hit
  rw [decide_eq_true_eq.mpr full] at capacityTest
  obtain ⟨t,P,b',n,go,ptr,done,paid⟩ := trio_split_runs compareTime large logical (heap.trans union) dis old
    e' extra clear active cached full finite input prepared different d
  have split_ := Routine.branch_runs (P:=fullMiss) (Q:=repair.bank width_) capacityTest go
  have both := Routine.branch_runs (P:=repair.bank width_) (Q:=capacity) hit split_
  have all_ := Routine.seq_runs (slot_ 62) ((thresholds.code 62).bank_runs extra load) both
  have size : u.size=s.size := congrArg (fun h => h.keys.card) heap
  have ownSize : ((u.extend e').extend extra).size=s.size := size
  rw [ownSize,size] at all_
  rw [heap] at done
  exact ⟨t,P,b',_,all_.mono le_rfl (by omega),ptr,done,paid.more (branchCost ..)⟩

theorem trio_execute (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (union : before_.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Ready c m own epoch fb source z a w) (e : Fin 16→Word) (extra : Fin width_→Word)
    (clear : ∀i,marker own a.descriptor=some (.ptr i) → i∉source.keys)
    (active : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (full : 2*degree c.exponent≤z.2.arity) (different : order c x 1 z≠.eq)
    (cached : Cached epoch.tree.extents 1 z) (finite : ∀j,c.active j → j<epoch.tree.fresh)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x))) (query : before_.reg (ρ 22)=.ptr i)
    (page : before_.reg (ρ 20)=c.root) (side_ : before_.reg (ρ 21)=w)
    (degree_ : e 15=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃t P b' n,execute.Runs ((before_.extend e).extend extra) t n (peak before_.size c epoch x) ∧
      t.reg (regs (slot_ 0))=P.root ∧
      ExecutedRoot c P b' epoch x fb source frame before_.heap t.heap (t.reg (regs (slot_ 1))) ∧
      Charged M c P epoch x m b' n (budget N M c epoch x) := by
  have wide := old.attach (k:=before_.heap) (by rw [union];exact First.retain _ _)
  obtain ⟨found,seek,heap,args⟩ := descend_runs limit compareTime wide input query page side_
  have split_ : (small found).heap=own ∪ frame := heap.trans union
  obtain ⟨v,P,b',n,go,ptr,done,paid⟩ := trio_local compareTime large logical split_ dis old
    e extra clear active full different cached finite input args degree_
  obtain ⟨t,run,eq,root_,side⟩ := invoke_runs (found:=found) go
  have all_ := Routine.seq_runs (regs (slot_ 62)) ((descend.bank 16).bank_runs extra (descend.bank_runs e seek)) run
  have size : (small found).size=before_.size := congrArg (fun h => h.keys.card) heap
  obtain ⟨fee,enough⟩ := bound N M c x old.root_ before_.size n
  rw [size] at all_
  refine ⟨t,P,b',_,all_.mono le_rfl (max_le enough le_rfl),root_.trans ptr,?_,paid.more fee⟩
  · rw [eq,side,←heap];exact done
end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
