module

public import DCH.Hull.ChartBucketRisePatchProbeCount
import Mathlib.Tactic

/-! Run the hierarchy search, inspect the bottom arity and release all temporary frames before choosing the update arm. The extra comparison and both walks are charged to the key. -/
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


def search : FullProg := .seq (ρ 46) compareLeaf
  (.seq (ρ 46) (testZero.routine 6) (.seq (ρ 46) check clearFull))

theorem clear_decision (decision : Seek.Decided c fb height nodeX x i before_ found) :
    ∃v,clearFull.Runs found v (4*count c x (height+1) nodeX+3) found.size ∧
      v.heap=before_.heap ∧ fits.target v=fits.target found := by
  obtain ⟨u,path,heap,reg,head,zero⟩ := decision.trace
  obtain ⟨w,call,h⟩ := clear_runs path (RegisterMap.gather ports found) heap head zero (reg 23 (by decide))
  have go := RegisterMap.runs clear ports found.reg call
  rw [RegisterMap.store_gather] at go
  have kept (l : Fin 47) (hi : 36≤l.val) :
      (RegisterMap.store ports found.reg w).reg (ρ l)=found.reg (ρ l) :=
    RegisterMap.outside ports found.reg w.reg (fun idx => outside idx l hi)
  refine ⟨_,go,h,?_⟩
  simp only [fits,Comparison.target,kept 40 (by decide),kept 41 (by decide)]

theorem search_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m before_.heap frame epoch fb q w)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : before_.reg (ρ 22)=.ptr i) (atNode : before_.reg (ρ 20)=c.root)
    (side : before_.reg (ρ 21)=w)
    (degree_ : before_.reg (ρ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) :
    ∃v,search.Runs before_ v (Seek.bound N M c epoch x+10) (before_.size+1+keyTime c epoch x) ∧
      v.heap=before_.heap ∧ fits.target v=some (decide (Fits c epoch x)) := by
  obtain ⟨k,t,_,_,_,tree_,_⟩ := old.pages
  have root_ := tree_.ready.root_
  have wide := LeafPage.lift_archive old.archive (mask_keep _ _)
  obtain ⟨u,seek,decided,_,_⟩ := compareLeaf_runs limit compareTime before_ wide
    (Split.Log.extended old.stable (mask_keep _ _)) t root_ x (input.mono old.payload) query atNode side
  obtain ⟨v,flag,size,done,test,_⟩ := mark decided
  obtain ⟨z,run,same,end_,value⟩ := check_runs done root_ degree_ positive test
  obtain ⟨y,last,heap,ret⟩ := clear_decision end_
  have both := Routine.seq_runs (ρ 46) seek (Routine.seq_runs (ρ 46) flag
    (Routine.seq_runs (ρ 46) run last))
  have bill := expense_le (c:=c) N x root_
  have space := count_le (c:=c) x root_
  have cap := seek.output_size
  refine ⟨y,both.mono ?_ (by omega),heap,ret.trans value⟩
  unfold Seek.price Seek.bound
  omega

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
