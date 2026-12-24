module

public import DCH.Hull.ChartBucketRisePatchProbePort
public import DCH.Hull.ChartBucketRisePatchEndpointInitial
import Mathlib.Tactic

/-! One physical continuation for fitting searches at arbitrary heights and for the first positive-height root split. Both arms return the same reusable endpoint representation. -/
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

def CanInsert (c : Config) (epoch : Epoch) (x : Leaf) :=
  Fits c epoch x ∨ ∃z : Parent,epoch.tree.root=.live 1 z

def test := Comparison.less (key 40) (key 41)
def arm (onSplit : Local) (field : Fin 6) : Program := .branch test
  ((ChildEdit.Ancestor.InPlacePort.call onSplit field).bank width_) (promote field)
def edit (onSplit : Local) (field : Fin 6) : Program :=
  .seq (lane 6) ((readKey field).bank width_) (arm onSplit field)

def keyCost (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  probeTime N M c epoch x + fee N M c epoch x + 179
def keySpace (size : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  max (space_ size c epoch x) (peak size c epoch x)

theorem test_eq (s : Renew.Mem) (extra : Fin width_→Word) :
    test.target (s.extend extra)=enough.target s := by
  simp only [test,enough,key,pin,Comparison.target,Store.extend,Fin.addCases_left]

theorem key_charge (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :
    budget N M c epoch x+17≤fee N M c epoch x+177 := by
  unfold budget ChildEdit.Ancestor.InPlacePort.fee ChildEdit.Ancestor.directTime
    Seek.bound ChildEdit.Ancestor.ascentTime Rise.price
  rw [Nat.add_mul];omega

set_option maxRecDepth 4096 in
theorem arm_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (old : Endpoint c m before.heap frame epoch fb q w)
    (cursor : Cursor c w (.ptr j) before) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (allow : CanInsert c epoch x)
    (ready : enough.target before=some (decide (Fits c epoch x)))
    (extra : Fin width_→Word) (onSplit : Local) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,
      (arm onSplit field).Runs (before.extend extra) (t.extend e) n (keySpace before.size c epoch x) ∧
      Cursor P (t.reg (δ 2)) (.ptr j) t ∧ Pins before t ∧ t.reg degreeSlot=before.reg degreeSlot ∧
      ExecutedRoot c P b' epoch x fb q frame before.heap t.heap (t.reg (δ 2)) ∧
      Charged M c P epoch x m b' n (fee N M c epoch x+178) := by
  have pos : 0<degree c.exponent := Nat.lt_of_lt_of_le (by decide) (epoch_parameters large).1
  have flag := (test_eq before extra).trans ready
  by_cases fit : Fits c epoch x
  · rw [decide_eq_true fit] at flag
    obtain ⟨t,P,b',go,cur,pins,deg,done,funds⟩ :=
      ChildEdit.Ancestor.InPlacePort.call_runs limit compareTime old cursor logical x fit
        field rd ptr input degree_ pos onSplit
    have run := Routine.branch_runs (P:=(ChildEdit.Ancestor.InPlacePort.call onSplit field).bank width_)
      (Q:=promote field) flag ((ChildEdit.Ancestor.InPlacePort.call onSplit field).bank_runs extra go)
    have paid := ChildEdit.Ancestor.Executed.charge (M:=M) (time:=fee N M c epoch x) funds
    refine ⟨t,extra,P,b',_,run.mono le_rfl ?_,cur,pins,deg,done,paid.more (by omega)⟩
    change max before.size _≤_
    exact max_le (le_trans (by unfold ChildEdit.Ancestor.InPlacePort.space;omega :
      before.size≤space_ before.size c epoch x) (le_max_left ..)) (le_max_left ..)
  · rw [decide_eq_false_iff_not.mpr fit] at flag
    obtain ⟨z,root_⟩ := allow.resolve_left fit
    obtain ⟨a,page,valid,clear,active⟩ := old.flat root_
    have full : 2*degree c.exponent≤z.2.arity := by
      by_contra! small
      apply fit
      intro k t ptr
      have eq := ptr.symm.trans root_
      obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj eq).1
      obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj eq).2
      exact .inr small
    have miss : order c x 1 z≠.eq := by
      intro hit
      apply fit
      intro k t ptr
      have eq := ptr.symm.trans root_
      obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj eq).1
      obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj eq).2
      exact .inl hit
    obtain ⟨t,e,P,b',n,go,cur,pins,deg,done,paid⟩ :=
      promote_runs limit compareTime large logical page valid clear active full miss cursor field rd ptr
        extra input degree_
    have run := Routine.branch_runs (P:=(ChildEdit.Ancestor.InPlacePort.call onSplit field).bank width_)
      (Q:=promote field) flag go
    have bound := key_charge N M c epoch x
    refine ⟨t,e,P,b',_,run.mono le_rfl ?_,cur,pins,deg,done,paid.more (by omega)⟩
    change max before.size _≤_
    exact max_le (le_trans (by unfold peak;omega : before.size≤peak before.size c epoch x)
      (le_max_right ..)) (le_max_right ..)

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
