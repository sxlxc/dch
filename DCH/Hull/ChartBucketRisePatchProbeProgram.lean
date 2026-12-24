module

public import DCH.Hull.ChartBucketRisePatchProbeLoop
import Mathlib.Tactic

/-! Starting from the report header initializes the cursor and runs the endpoint loop through the final nil link. -/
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

def accepts (c : Config) (epoch : Epoch) (ids : List ℕ) (ticket : Point→ℕ)
    (rs : List Sentinels.Symbolic.Report) :=
  CanPass ⟨c,epoch,ids,ticket,rs⟩ [] (endpoints rs)

theorem program_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Stream.Legal c epoch ids ticket rs)
    (old : Endpoint c m before.heap frame epoch fb q (before.reg (δ 2)))
    (root_ : before.reg (δ 1)=c.root)
    (input : Stream.Input c q fb ticket (before.reg (δ 0)) rs)
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (allow : accepts c epoch ids ticket rs)
    (extra : Fin width_→Word) (onSplit : Local) :
    let r₀ : Base := ⟨c,epoch,ids,ticket,rs⟩
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,
      (program onSplit).Runs (before.extend extra) (t.extend e) n (before.size+n) ∧
      Trail M r₀ c P m b' [] (endpoints rs) fb q frame before t .nil n
        (8+rate N M*(Renew.keys c epoch rs).time) := by
  intro r₀
  obtain ⟨u,init_,same,cursor⟩ := Renew.init before root_
  have one : Trail M r₀ c c m m [] [] fb q frame before u (before.reg (δ 0)) 7 7 :=
    Trail.same old same.heap cursor.nav cursor ⟨same.kept _ (by decide),same.kept _ (by decide)⟩
      (init_degree init_) _
  obtain ⟨v,e,P,b',n,run,done⟩ := loop_runs (r₀:=r₀) (pre:=[]) (rs:=rs) limit compareTime
    large logical one.state one.resume one.cursor input (one.degree_.trans degree_) allow extra onSplit
  have full := Routine.seq_runs (lane 6) ((Renew.begin_.code (δ 6)).bank_runs extra init_) run
  refine ⟨v,e,P,b',_,full.peak_by_time,(one.trans done).mono ?_⟩
  change 7+1+n+(7+rate N M*(Renew.keys c epoch rs).time)≤_
  omega

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
