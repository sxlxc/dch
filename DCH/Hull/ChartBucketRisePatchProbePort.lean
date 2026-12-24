module

public import DCH.Hull.ChartBucketRisePatchProbeRun
import Mathlib.Tactic

/-! Use the transaction scratch bank for the temporary descent. The packet source, row cursor, first seven public words and cached degree survive the executable split test. -/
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


local notation "ρ₁" => Renew.low
local notation "δ" => Renew.high
local notation "readBase" => ChildEdit.Ancestor.InPlacePort.base
local notation "readWide" => ChildEdit.Ancestor.InPlacePort.wide

def banked : Renew.Prog := ((search.bank 16).bank 2).bank 7
def readKey (field : Fin 6) : Renew.Prog := .seq (δ 6)
  ((ChildEdit.Ancestor.InPlacePort.setup field).code (δ 6)) banked
def enough := Comparison.less (ρ₁ 40) (ρ₁ 41)

theorem banked_runs {time space : ℕ}
    (run : search.Runs (readBase before) found time space) :
    ∃v,banked.Runs before v time space ∧ v.heap=found.heap ∧
      (∀j,v.reg (δ j)=before.reg (δ j)) ∧ v.reg degreeSlot=before.reg degreeSlot ∧
      enough.target v=fits.target found := by
  let u := before.base (K:=7)
  have first := search.bank_runs ((readWide before).extra (K:=16)) run
  unfold ChildEdit.Ancestor.InPlacePort.base at first
  rw [Store.extend_base] at first
  have second := (search.bank 16).bank_runs (u.extra (K:=2)) first
  change ((search.bank 16).bank 2).Runs ((u.base (K:=2)).extend (u.extra (K:=2))) _ _ _ at second
  rw [Store.extend_base] at second
  have go := ((search.bank 16).bank 2).bank_runs (before.extra (K:=7)) second
  unfold u at go;rw [Store.extend_base] at go
  refine ⟨_,go,rfl,?_,?_,?_⟩
  · intro j
    simp only [Renew.high,Store.extend,Fin.addCases_right]
    rfl
  · have eq : degreeSlot=Fin.castAdd 7 (Fin.natAdd Adapter.W (1 : Fin 2)) := rfl
    simp only [eq,Store.extend,Fin.addCases_left,Fin.addCases_right]
    rfl
  · simp only [enough,fits,Comparison.target,Renew.low,Carry.route,Up.port,Store.extend,
      Fin.addCases_left]

def probeTime (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  8+1+(Seek.bound N M c epoch x+10)

structure Probed (c : Config) (epoch : Epoch) (x : Leaf) (s v : Renew.Mem) : Prop where
  heap : v.heap=s.heap
  keep : ∀j,v.reg (δ j)=s.reg (δ j)
  degree_ : v.reg degreeSlot=s.reg degreeSlot
  test : enough.target v=some (decide (Fits c epoch x))

theorem readKey_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m before.heap frame epoch fb q w)
    (cursor : Cursor c w (.ptr j) before) (field : Fin 6) (rd : q.lookup j=some row)
    (ptr : row field=.ptr i) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) :
    ∃v,(readKey field).Runs before v (probeTime N M c epoch x) (before.size+1+keyTime c epoch x) ∧
      Probed c epoch x before v := by
  obtain ⟨u,first,heap,arg,root_,nav,d,regs,same⟩ :=
    ChildEdit.Ancestor.InPlacePort.setup_runs old cursor field rd ptr
  have eq : (readBase u).heap=before.heap := heap
  have ready : Endpoint c m (readBase u).heap frame epoch fb q w := by rw [eq];exact old
  obtain ⟨t,go,h,flag⟩ := search_runs limit compareTime ready input arg root_ nav (d.trans degree_) positive
  obtain ⟨v,run,heap',high',deg,test⟩ := banked_runs (before:=u) go
  have size : (readBase u).size=before.size := congrArg (fun k => k.keys.card) heap
  rw [size] at run
  exact ⟨v,(Routine.seq_runs (δ 6) first run).mono le_rfl (max_le (by omega) le_rfl),
    heap'.trans (h.trans eq),fun j => (high' j).trans (regs j),deg.trans same,test.trans flag⟩

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
