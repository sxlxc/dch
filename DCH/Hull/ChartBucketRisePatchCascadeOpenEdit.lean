module

public import DCH.Hull.ChartBucketRisePatchCascadeOpenPort
import Mathlib.Tactic

/-! The capacity test dispatches to the compact editor or the full upward pass, with a single charge for either case. -/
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

def arm (field : Fin 6) : Program := .branch test
  ((ChildEdit.Ancestor.InPlacePort.call (Routine.skip 63 6) field).bank width_) (spill field)
def edit (field : Fin 6) : Program :=
  .seq (lane 6) ((readKey field).bank width_) (arm field)

def keyCost (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  Probe.keyCost N M c epoch x + 60108*keyTime c epoch x + 41400

set_option maxRecDepth 4096 in
theorem arm_runs
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (old : Endpoint c m before.heap frame epoch fb q w)
    (cursor : Cursor c w (.ptr j) before) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (ready : enough.target before=some (decide (Fits c epoch x)))
    (extra : Fin width_→Word) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,
      (arm field).Runs (before.extend extra) (t.extend e) n (before.size+n) ∧
      Cursor P (t.reg (δ 2)) (.ptr j) t ∧ Pins before t ∧ t.reg degreeSlot=before.reg degreeSlot ∧
      ExecutedRoot c P b' epoch x fb q frame before.heap t.heap (t.reg (δ 2)) ∧
      Charged M c P epoch x m b' n (fee N M c epoch x+60108*keyTime c epoch x+41400) := by
  have pos : 0<degree c.exponent := Nat.lt_of_lt_of_le (by decide) (epoch_parameters large).1
  have flag := (test_eq before extra).trans ready
  by_cases fit : Fits c epoch x
  · rw [decide_eq_true fit] at flag
    obtain ⟨t,P,b',go,cur,pins,deg,done,funds⟩ :=
      ChildEdit.Ancestor.InPlacePort.call_runs limit compareTime old cursor logical x fit
        field rd ptr input degree_ pos (Routine.skip 63 6)
    have run := Routine.branch_runs (P:=(ChildEdit.Ancestor.InPlacePort.call (Routine.skip 63 6) field).bank width_)
      (Q:=spill field) flag ((ChildEdit.Ancestor.InPlacePort.call (Routine.skip 63 6) field).bank_runs extra go)
    have paid := ChildEdit.Ancestor.Executed.charge (M:=M) (time:=fee N M c epoch x) funds
    exact ⟨t,extra,P,b',_,run.peak_by_time,cur,pins,deg,done,paid.more (by omega)⟩
  · rw [decide_eq_false_iff_not.mpr fit] at flag
    obtain ⟨t,e,P,b',n,go,cur,pins,deg,done,paid⟩ :=
      spill_runs limit compareTime large logical old fit cursor field rd ptr input degree_ extra
    have run := Routine.branch_runs
      (P:=(ChildEdit.Ancestor.InPlacePort.call (Routine.skip 63 6) field).bank width_)
      (Q:=spill field) flag go
    refine ⟨t,e,P,b',_,run.peak_by_time,cur,pins,deg,done,paid.more ?_⟩
    unfold Publish.fee Entry.budget registerCost ChildEdit.Ancestor.InPlacePort.fee
    omega

set_option maxRecDepth 4096 in
theorem edit_runs
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (old : Endpoint c m before.heap frame epoch fb q w)
    (cursor : Cursor c w (.ptr j) before) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (extra : Fin width_→Word) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,
      (edit field).Runs (before.extend extra) (t.extend e) n (before.size+n) ∧
      Cursor P (t.reg (δ 2)) (.ptr j) t ∧ Pins before t ∧ t.reg degreeSlot=before.reg degreeSlot ∧
      ExecutedRoot c P b' epoch x fb q frame before.heap t.heap (t.reg (δ 2)) ∧
      Charged M c P epoch x m b' n (keyCost N M c epoch x) := by
  have pos : 0<degree c.exponent := Nat.lt_of_lt_of_le (by decide) (epoch_parameters large).1
  obtain ⟨u,probe,ready⟩ := readKey_runs limit compareTime old cursor field rd ptr input degree_ pos
  have entry : Endpoint c m u.heap frame epoch fb q w := by rw [ready.heap];exact old
  have cur : Cursor c w (.ptr j) u := ⟨(ready.keep _).trans cursor.root,(ready.keep _).trans cursor.nav,
    (ready.keep _).trans cursor.current,(ready.keep _).trans cursor.zero,(ready.keep _).trans cursor.flag⟩
  obtain ⟨t,e,P,b',n,branch_,after_,pins,deg,done,charge⟩ :=
    arm_runs limit compareTime large logical entry cur field rd ptr input (ready.degree_.trans degree_)
      ready.test extra
  have size : u.size=before.size := congrArg (fun a => a.keys.card) ready.heap
  rw [size] at branch_
  rw [ready.heap] at done
  have full := Routine.seq_runs (lane 6) ((readKey field).bank_runs extra probe) branch_
  refine ⟨t,e,P,b',_,full.peak_by_time,after_,
    Pins.trans ⟨ready.keep _,ready.keep _⟩ pins,deg.trans ready.degree_,done,charge.more ?_⟩
  unfold keyCost Probe.keyCost;omega

end FullEdit
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
