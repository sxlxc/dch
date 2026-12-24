module

public import DCH.Hull.ChartBucketRisePatchProbeStep
import Mathlib.Tactic

/-! Both endpoints are tested independently and the second uses the changed root. The cursor advances by reading the next pointer in the actual report row. -/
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


local notation "δ" => Renew.high
local notation "fee" => ChildEdit.Ancestor.InPlacePort.fee
local notation "space_" => ChildEdit.Ancestor.InPlacePort.space


open ChildEdit.Ancestor.InPlacePort (transfer_fits)

variable {pre suffix suffix' : List Leaf} {ref_ : Config} {mid : Renew.Mem}
  {time time' amount amount' : ℕ} {cur cur' : Word}
  {packet reports : List Sentinels.Symbolic.Report}


variable {r₀ : Base}
open ChildEdit.Ancestor.InPlacePort (init_degree advance_degree)

def CanPass (r₀ : Base) (pre : List Leaf) : List Leaf → Prop
  | [] => True
  | x::xs => CanInsert r₀.registry (r₀.atKeys pre) x ∧ CanPass r₀ (pre++[x]) xs

def body (onSplit : Local) : Program :=
  .seq (lane 6) (edit onSplit 2)
    (.seq (lane 6) (edit onSplit 3) ((Renew.advance.code (δ 6)).bank width_))

def cost (N M : ℕ) (r₀ : Base) (pre : List Leaf) (rep : Sentinels.Symbolic.Report) :=
  keyPrice N M r₀ pre rep.lo + keyPrice N M r₀ (pre++[rep.lo]) rep.hi + 7

set_option maxRecDepth 4096 in
theorem body_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤r₀.registry.exponent) (logical : r₀.valid)
    (old : Endpoint c m before.heap frame (r₀.atKeys pre) fb q w)
    (cont : Buckets.Continuation r₀.registry c q q fb)
    (cursor : Cursor c w (.ptr j) before) (rd : q.lookup j=some row)
    (keys : PairAt q fb r₀.registry.tag (row 2) (row 3)
      (Key.named r₀.registry.tag rep.lo) (Key.named r₀.registry.tag rep.hi))
    (degree_ : before.reg degreeSlot=.scalar ((degree r₀.registry.exponent:ℕ):ℝ))
    (lo : CanInsert r₀.registry (r₀.atKeys pre) rep.lo)
    (hi : CanInsert r₀.registry (r₀.atKeys (pre++[rep.lo])) rep.hi)
    (extra : Fin width_→Word) (onSplit : Local) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,
      (body onSplit).Runs (before.extend extra) (t.extend e) n (before.size+n) ∧
      Trail M r₀ c P m b' pre (pre++[rep.lo]++[rep.hi]) fb q frame before t (row 0) n
        (cost N M r₀ pre rep) := by
  obtain ⟨l,r,low,high,lower,upper⟩ := keys
  obtain ⟨u,f,mid,g,tw,first,left⟩ :=
    step_runs limit compareTime large logical old cont cursor 2 rd low lower degree_ lo extra onSplit
  obtain ⟨v,e,P,b',tn,next_,right⟩ :=
    step_runs limit compareTime large logical left.state (cont.trans left.resume) left.cursor 3 rd high upper
      (left.degree_.trans degree_) hi f onSplit
  have read := mask_keep _ _ _ _ (right.state.archive.reads _ _ (right.state.payload _ _ rd))
  obtain ⟨t,go,same,cur⟩ := Renew.advance_runs (v:=v) right.cursor read rfl (fun _ => rfl)
  have done := Trail.same (M:=M) right.state same.heap (same.kept 2 (by decide)) cur
    ⟨same.kept _ (by decide),same.kept _ (by decide)⟩ (advance_degree right.cursor read go) 5
  have run := Routine.seq_runs (lane 6) first
    (Routine.seq_runs (lane 6) next_ ((Renew.advance.code (δ 6)).bank_runs e go))
  exact ⟨t,e,P,b',_,run.peak_by_time,((left.trans right).trans done).mono (by unfold cost;omega)⟩

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
