module

public import DCH.Hull.ChartBucketRisePatchCascadeOpenPass
import Mathlib.Tactic

/-! Budget the two endpoint operations per report. Increasing the rate by a fixed constant also accounts for recording all split events. -/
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

def accountIndex (N : ℕ) := N+1670
def rate (N M : ℕ) := Probe.rate (accountIndex N) M
def allowance (N M : ℕ) (r₀ : Probe.Base) (pre : List Leaf) (rs : List Sentinels.Symbolic.Report) :=
  rate N M * (Renew.keys r₀.registry (r₀.atKeys pre) rs).time

theorem rate_eq (N M : ℕ) : rate N M=Probe.rate N M+60120 := by
  unfold rate accountIndex Probe.rate ChildEdit.Ancestor.InPlacePort.rate Seek.factor
  omega

theorem charge (N M : ℕ) (r₀ : Probe.Base) (pre : List Leaf) (rep : Sentinels.Symbolic.Report)
    (rs : List Sentinels.Symbolic.Report) :
    cost N M r₀ pre rep + 2 + allowance N M r₀ (pre++[rep.lo]++[rep.hi]) rs ≤
      allowance N M r₀ pre (rep::rs) := by
  let a := r₀.atKeys pre
  let c := r₀.registry
  have eq : (Renew.keys c a (rep::rs)).time =
      keyTime c a rep.lo+(keyTime c (Split.inserted c a rep.lo) rep.hi+
        (Renew.keys c (Feed.next c a rep) rs).time+1)+1 := rfl
  have lo : r₀.atKeys (pre++[rep.lo])=Split.inserted c a rep.lo := snoc ..
  have hi : r₀.atKeys (pre++[rep.lo]++[rep.hi])=Feed.next c a rep := by
    rw [Probe.Base.atKeys,snoc,snoc];rfl
  have paid := Probe.charge N M r₀ pre rep rs
  unfold Probe.cost Probe.keyPrice Probe.allowance at paid
  rw [lo,hi] at paid
  unfold cost keyPrice allowance keyCost
  rw [lo,hi,rate_eq,Nat.add_mul,Nat.add_mul]
  change Probe.keyCost N M c a rep.lo + 60108*keyTime c a rep.lo + 41400 +
      (Probe.keyCost N M c (Split.inserted c a rep.lo) rep.hi +
        60108*keyTime c (Split.inserted c a rep.lo) rep.hi + 41400) + 7 + 2 +
      (Probe.rate N M*(Renew.keys c (Feed.next c a rep) rs).time +
        60120*(Renew.keys c (Feed.next c a rep) rs).time) ≤
        Probe.rate N M*(Renew.keys c a (rep::rs)).time + 60120*(Renew.keys c a (rep::rs)).time
  change Probe.keyCost N M c a rep.lo + Probe.keyCost N M c (Split.inserted c a rep.lo) rep.hi +
    7+2+Probe.rate N M*(Renew.keys c (Feed.next c a rep) rs).time ≤
      Probe.rate N M*(Renew.keys c a (rep::rs)).time at paid
  omega

def loop := Routine.repeatWhile more (lane 6) body
def program : Program := .seq (lane 6)
  ((Renew.begin_.code (δ 6)).bank width_) loop

set_option maxRecDepth 4096 in
theorem loop_runs
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤r₀.registry.exponent) (logical : r₀.valid)
    (old : Endpoint c m before.heap frame (r₀.atKeys pre) fb q w)
    (cont : Buckets.Continuation r₀.registry c q q fb)
    (cursor : Cursor c w cur before)
    (input : Stream.Input r₀.registry q fb r₀.ticket cur rs)
    (degree_ : before.reg degreeSlot=.scalar ((degree r₀.registry.exponent:ℕ):ℝ))
    (extra : Fin width_→Word) :
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,
      loop.Runs (before.extend extra) (t.extend e) n (before.size+n) ∧
      Trail M r₀ c P m b' pre (pre++endpoints rs) fb q frame before t .nil n
        (allowance N M r₀ pre rs) := by
  induction rs generalizing pre c m w cur before extra with
  | nil =>
    have eq : cur=.nil := input
    subst cur
    have no : more.target (before.extend extra)=some false := by
      rw [more_eq];simp [Renew.test,Comparison.target,cursor.zero,cursor.flag,ResidentCommands.marker]
    have least : 1≤allowance N M r₀ pre [] := by change 1≤rate N M*1;rw [rate_eq];omega
    have done := Trail.same (M:=M) old (afterM:=before) rfl cursor.nav cursor ⟨rfl,rfl⟩ rfl 1
    rw [show Sentinels.Symbolic.endpoints []=[] from rfl,List.append_nil]
    exact ⟨before,extra,c,m,1,(Routine.while_done no).peak_by_time,done.mono (by omega)⟩
  | cons rep rs ih =>
    obtain ⟨j,row,rfl,rd,both,_,rest⟩ := input
    have yes : more.target (before.extend extra)=some true := by
      rw [more_eq];simp [Renew.test,Comparison.target,cursor.zero,cursor.flag,ResidentCommands.marker]
    obtain ⟨u,f,mid,g,n,step,done⟩ :=
      body_runs limit compareTime large logical old cont cursor rd both degree_ extra
    obtain ⟨v,e,P,b',w,run,after_⟩ := ih done.state (cont.trans done.resume) done.cursor rest
      (done.degree_.trans degree_) f
    have full := Routine.while_step yes step run
    have sum := done.trans after_
    have price := charge N M r₀ pre rep rs
    have join : pre++[rep.lo]++[rep.hi]++endpoints rs=pre++endpoints (rep::rs) := by
      rw [List.append_assoc,List.append_assoc];rfl
    rw [join] at sum
    exact ⟨v,e,P,b',_,full.peak_by_time,sum.mono (by omega)⟩

theorem program_runs
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤c.exponent) (logical : Stream.Legal c epoch ids ticket rs)
    (old : Endpoint c m before.heap frame epoch fb q (before.reg (δ 2)))
    (root_ : before.reg (δ 1)=c.root)
    (input : Stream.Input c q fb ticket (before.reg (δ 0)) rs)
    (degree_ : before.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (extra : Fin width_→Word) :
    let r₀ : Probe.Base := ⟨c,epoch,ids,ticket,rs⟩
    ∃t : Renew.Mem,∃e : Fin width_→Word,∃P b' n,
      program.Runs (before.extend extra) (t.extend e) n (before.size+n) ∧
      Trail M r₀ c P m b' [] (endpoints rs) fb q frame before t .nil n
        (8+rate N M*(Renew.keys c epoch rs).time) := by
  intro r₀
  obtain ⟨u,init_,same,cursor⟩ := Renew.init before root_
  have one : Trail M r₀ c c m m [] [] fb q frame before u (before.reg (δ 0)) 7 7 :=
    Trail.same old same.heap cursor.nav cursor ⟨same.kept _ (by decide),same.kept _ (by decide)⟩
      (init_degree init_) _
  obtain ⟨v,e,P,b',n,run,done⟩ := loop_runs (r₀:=r₀) (pre:=[]) (rs:=rs) limit compareTime
    large logical one.state one.resume one.cursor input (one.degree_.trans degree_) extra
  have full := Routine.seq_runs (lane 6) ((Renew.begin_.code (δ 6)).bank_runs extra init_) run
  refine ⟨v,e,P,b',_,full.peak_by_time,(one.trans done).mono ?_⟩
  change 7+1+n+(7+rate N M*(Renew.keys c epoch rs).time)≤_
  omega

end FullEdit
end Adapter
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
