module

public import DCH.Hull.ChartBucketRisePatchProbeCharge
import Mathlib.Tactic

/-! The report loop performs the physical split test on both endpoints of every packet row. No split position or split record is supplied as program input. -/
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

def more := Comparison.equal (lane 6) (lane 5)
def loop (onSplit : Local) := Routine.repeatWhile more (lane 6) (body onSplit)
def program (onSplit : Local) : Program := .seq (lane 6)
  ((Renew.begin_.code (δ 6)).bank width_) (loop onSplit)

theorem more_eq (s : Renew.Mem) (extra : Fin width_→Word) :
    more.target (s.extend extra)=Renew.test.target s := by
  simp only [more,Renew.test,lane,pin,Comparison.target,Store.extend,Fin.addCases_left]

set_option maxRecDepth 4096 in
theorem loop_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤r₀.registry.exponent) (logical : r₀.valid)
    (old : Endpoint c m before.heap frame (r₀.atKeys pre) fb q w)
    (cont : Buckets.Continuation r₀.registry c q q fb)
    (cursor : Cursor c w cur before)
    (input : Stream.Input r₀.registry q fb r₀.ticket cur rs)
    (degree_ : before.reg degreeSlot=.scalar ((degree r₀.registry.exponent:ℕ):ℝ))
    (allow : CanPass r₀ pre (endpoints rs))
    (extra : Fin width_→Word) (onSplit : Local) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,
      (loop onSplit).Runs (before.extend extra) (t.extend e) n (before.size+n) ∧
      Trail M r₀ c P m b' pre (pre++endpoints rs) fb q frame before t .nil n
        (allowance N M r₀ pre rs) := by
  induction rs generalizing pre c m w cur before extra with
  | nil =>
    have eq : cur=.nil := input
    subst cur
    have no : more.target (before.extend extra)=some false := by
      rw [more_eq];simp [Renew.test,Comparison.target,cursor.zero,cursor.flag,ResidentCommands.marker]
    have least : 1≤allowance N M r₀ pre [] := by change 1≤rate N M*1;unfold rate;omega
    have done := Trail.same (M:=M) old (afterM:=before) rfl cursor.nav cursor ⟨rfl,rfl⟩ rfl 1
    rw [show Sentinels.Symbolic.endpoints []=[] from rfl,List.append_nil]
    exact ⟨before,extra,c,m,1,(Routine.while_done no).peak_by_time,done.mono (by omega)⟩
  | cons rep rs ih =>
    obtain ⟨j,row,rfl,rd,both,_,rest⟩ := input
    have yes : more.target (before.extend extra)=some true := by
      rw [more_eq];simp [Renew.test,Comparison.target,cursor.zero,cursor.flag,ResidentCommands.marker]
    change CanPass r₀ pre (rep.lo::rep.hi::endpoints rs) at allow
    rw [CanPass,CanPass] at allow
    obtain ⟨u,f,mid,g,n,step,done⟩ :=
      body_runs limit compareTime large logical old cont cursor rd both degree_ allow.1 allow.2.1 extra onSplit
    obtain ⟨v,e,P,b',w,run,after_⟩ := ih done.state (cont.trans done.resume) done.cursor rest
      (done.degree_.trans degree_) allow.2.2 f
    have full := Routine.while_step yes step run
    have sum := done.trans after_
    have price := charge N M r₀ pre rep rs
    have join : pre++[rep.lo]++[rep.hi]++endpoints rs=pre++endpoints (rep::rs) := by
      rw [List.append_assoc,List.append_assoc];rfl
    rw [join] at sum
    exact ⟨v,e,P,b',_,full.peak_by_time,sum.mono (by omega)⟩

end Probe
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
