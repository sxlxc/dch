module

public import DCH.Hull.ChartBucketRisePatchPortAllowed
import Mathlib.Tactic

/-! The two endpoints of a report are read and inserted in order, using the hierarchy recovered from the first call. -/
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

namespace ChildEdit
variable {names : Names} {g : ℕ} {a' : Layout}
open Incremental.ResidentBase (emptyImage)


namespace Ancestor
open Carry (Tip Tier Shelf Agree namedStore namedFocus Element)
open NavigationRepairFocus (prior following)
variable {height : ℕ} {parent : Tier (height+2)} {nodeX : Tier (height+1)}
    {page : ℕ→ℕ} {T L R : Layout}

open Perturb Filter
namespace InPlacePort
open Renew (Cursor high)
open Feed (Pins)
local notation "κ" => Renew.low
local notation "ξ" => NavigationRoute.port

variable {N M : ℕ} {s₀ t₀ : Renew.Mem} {row : Batch.Cell}
    {s₁ t₁ : Renew.Mem} {cur : Word}

open Sentinels.Symbolic (endpoints)
variable {rs : List Sentinels.Symbolic.Report} {rep : Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {gone : List ℕ} {xs : List Leaf}

def pair (onSplit : Local) := Routine.seq (high 6) (call onSplit 2) (call onSplit 3)
def debit (N M : ℕ) (c : Config) (epoch : Epoch) (rep : Sentinels.Symbolic.Report) :=
  fee N M c epoch rep.lo+1+fee N M c (Split.inserted c epoch rep.lo) rep.hi
def peakCost (c : Config) (epoch : Epoch) (rep : Sentinels.Symbolic.Report) :=
  space 0 c epoch rep.lo+space 0 c (Split.inserted c epoch rep.lo) rep.hi

theorem endpoint_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m s₁.heap frame epoch fb q w)
    (cursor : Cursor c w (.ptr j) s₁)
    (current_ : Current c epoch) (fit_ : Fits c epoch x)
    (field : Fin 6) (rd : q.lookup j=some row) (ptr : row field=.ptr i)
    (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (degree_ : s₁.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (onSplit : Local) :
    ∃t post b,(call onSplit field).Runs s₁ t (fee N M c epoch x) (space s₁.size c epoch x) ∧
      Progress c post m b epoch (Split.inserted c epoch x) fb q frame s₁ t (.ptr j) := by
  obtain ⟨t,post,b,run,after,pins,same,done,assets⟩ := call_runs limit compareTime old cursor
    (current_ []) x fit_ field rd ptr input degree_ positive onSplit
  exact ⟨t,post,b,run,done.endpoint,done.cont,after,pins,same,assets,done.retained,done.previous⟩

theorem pair_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m s₁.heap frame epoch fb q w)
    (cursor : Cursor c w (.ptr j) s₁)
    (current_ : Current c epoch)
    (lo : Fits c epoch rep.lo) (hi : Fits c (Split.inserted c epoch rep.lo) rep.hi)
    (rd : q.lookup j=some row)
    (keys : PairAt q fb c.tag (row 2) (row 3) (Key.named c.tag rep.lo) (Key.named c.tag rep.hi))
    (degree_ : s₁.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (onSplit : Local) :
    ∃t post b,(pair onSplit).Runs s₁ t (debit N M c epoch rep) (s₁.size+peakCost c epoch rep) ∧
      Progress c post m b epoch (Feed.next c epoch rep) fb q frame s₁ t (.ptr j) := by
  obtain ⟨l,r,left_,right_,lower,upper⟩ := keys
  obtain ⟨u,mid,g,one,first⟩ := endpoint_runs limit compareTime old cursor current_ lo 2 rd left_ lower
    degree_ positive onSplit
  have key : SideAt fb mid.tag q r (.key (Key.named mid.tag rep.hi)) := by rw [first.resume.tag];exact upper
  have d : u.reg degreeSlot=.scalar ((degree mid.exponent:ℕ):ℝ) := by
    rw [first.degree_,first.resume.exponent,degree_]
  have pos : 0<degree mid.exponent := by rw [first.resume.exponent];exact positive
  obtain ⟨v,post,b,two,second⟩ := endpoint_runs limit compareTime first.state first.cursor
    ((current_.more _).transfer first.resume) (transfer_fits first.resume hi) 3 rd right_ key d pos onSplit
  obtain ⟨same,time⟩ := Feed.constant first.resume rep.hi (Split.inserted c epoch rep.lo)
  rw [same] at second
  have both := Routine.seq_runs (high 6) one two
  have bound := one.output_size
  refine ⟨v,post,b,both.mono ?_ ?_,first.trans second⟩
  · unfold debit fee directTime Seek.bound ascentTime Rise.price
    rw [time]
  · unfold peakCost space Rise.cap at *
    rw [time];omega

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
