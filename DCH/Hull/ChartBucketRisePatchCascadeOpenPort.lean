module

public import DCH.Hull.ChartBucketRisePatchCascadePublishMachine
import Mathlib.Tactic

/-! Run an overflowing insertion through the general upward pass while retaining the caller's cursor. -/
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


namespace FullEdit
open ChildEdit.Ancestor.Cascade
open Probe (Trail atKeys_push probeTime enough readKey readKey_runs test test_eq more more_eq)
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


variable {r₀ : Probe.Base}
open ChildEdit.Ancestor.InPlacePort (init_degree advance_degree)

def bridge := RegisterMap.program Publish.machine index

theorem bridge_runs (s : Adapter.State) {t : Machine} {time space}
    (exec : Publish.machine.Runs (((base s).extend ((wide s).extra (K:=16))).extend ((input s).extra (K:=width_))) t time space) :
    ∃u,bridge.Runs s u time space ∧ u.heap=t.heap ∧
      u.reg (key 0)=t.reg (regs (slot_ 0)) ∧ u.reg (key 1)=t.reg (regs (slot_ 1)) ∧
      u.reg (pin degreeSlot)=s.reg (pin degreeSlot) ∧ ∀j,u.reg (lane j)=s.reg (lane j) := by
  unfold base at exec;rw [Store.extend_base] at exec
  unfold wide at exec;rw [Store.extend_base] at exec
  unfold input at exec
  have run := RegisterMap.runs Publish.machine index s.reg exec
  rw [RegisterMap.store_gather] at run
  have at_ (j : Fin 47) := RegisterMap.inside index s.reg t.reg (regs (slot_ (Fin.castAdd 16 j)))
  simp only [loc] at at_
  exact ⟨_,run,rfl,at_ 0,at_ 1,RegisterMap.outside index s.reg t.reg degree_out,fun j => RegisterMap.outside index s.reg t.reg (outside j)⟩

def spill (field : Fin 6) : Program :=
  .seq (lane 6) (((ChildEdit.Ancestor.InPlacePort.setup field).code (Renew.high 6)).bank width_)
    (.seq (lane 6) bridge save)

set_option maxRecDepth 4096 in
theorem spill_runs
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (old : Endpoint c m before.heap frame epoch fb q w)
    (miss : ¬Fits c epoch x)
    (cursor : Cursor c w (.ptr j) before) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) (arg : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (extra : Fin width_→Word) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,(spill field).Runs (before.extend extra) (t.extend e) n
        (before.size+n) ∧ Cursor P (t.reg (Renew.high 2)) (.ptr j) t ∧
      Pins before t ∧ t.reg degreeSlot=before.reg degreeSlot ∧
      ExecutedRoot c P b' epoch x fb q frame before.heap t.heap (t.reg (Renew.high 2)) ∧
      Charged M c P epoch x m b' n (Publish.fee N M c epoch x+14) := by
  obtain ⟨s,first,heap,key_,root_,side,d,held,degreeKeep⟩ :=
    ChildEdit.Ancestor.InPlacePort.setup_runs old cursor field rd ptr
  let u := s.extend extra
  have start : (base u).heap=before.heap := heap
  have initial : Endpoint c m (base u).heap frame epoch fb q w := by rw [start];exact old
  have read (j) : (base u).reg (ρ j)=s.reg (Renew.low j) := by
    rw [low];simp only [u,key,pin,Store.extend,Fin.addCases_left]
  obtain ⟨t,P,b',n,go,ptr_,done,paid,_⟩ := Publish.machine_runs limit compareTime large logical initial
    miss arg ((read 22).trans key_) ((read 20).trans root_) ((read 21).trans side)
    ((read 26).trans (d.trans degree_)) ((wide u).extra (K:=16)) ((input u).extra (K:=width_))
  obtain ⟨v,run,eq,r₀,r₁,steady,keep⟩ := bridge_runs u go
  obtain ⟨out,e,last,final_,root,nav,end_,pins⟩ := save_more v
  have both := Routine.seq_runs (lane 6)
    (((ChildEdit.Ancestor.InPlacePort.setup field).code (Renew.high 6)).bank_runs extra first)
    (Routine.seq_runs (lane 6) run last)
  have preserve (j) (ne : j≠1) (off : j≠2) : out.reg (Renew.high j)=before.reg (Renew.high j) := by
    rw [pins j ne off,keep]
    simp only [u,lane,pin,Store.extend,Fin.addCases_left,held]
  refine ⟨out,e,P,b',_,both.peak_by_time,
    ⟨root.trans (r₀.trans ptr_),rfl,(preserve 4 (by decide) (by decide)).trans cursor.current,
      (preserve 5 (by decide) (by decide)).trans cursor.zero,(preserve 6 (by decide) (by decide)).trans cursor.flag⟩,
    ⟨preserve 0 (by decide) (by decide),preserve 3 (by decide) (by decide)⟩,
    end_.trans (steady.trans ?_),?_,paid.more (by omega)⟩
  · simp only [u,pin,Store.extend,Fin.addCases_left,degreeKeep]
  rw [final_,eq,nav,r₁,←start]
  exact done

end FullEdit
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
