module

public import DCH.Hull.ChartBucketRisePatchPortPublish
import Mathlib.Tactic

/-! After promoting a split root at the low endpoint, use the normal editor for the high endpoint and every remaining report. -/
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

def suffix (onSplit : Local) := Routine.seq (high 6) (call onSplit 3)
  (.seq (high 6) (Renew.advance.code (high 6)) (loop onSplit))

def suffixBill (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) (rs : List Sentinels.Symbolic.Report) :=
  fee N M c epoch x+1+(5+1+bill N M c (Split.inserted c epoch x) rs)
def suffixSize (c : Config) (epoch : Epoch) (x : Leaf) (rs : List Sentinels.Symbolic.Report) :=
  space 0 c epoch x+growth c (Split.inserted c epoch x) rs

theorem suffix_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m s₁.heap frame epoch fb q w) (cursor : Cursor c w (.ptr j) s₁)
    (current_ : Current c epoch) (rd : q.lookup j=some row) (ptr : row 3=.ptr i)
    (arg : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (input : Stream.Input c q fb ticket (row 0) rs)
    (room : Allows c epoch (x::endpoints rs))
    (degree_ : s₁.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (onSplit : Local) :
    ∃t post b,(suffix onSplit).Runs s₁ t (suffixBill N M c epoch x rs)
      (s₁.size+suffixSize c epoch x rs) ∧
      Progress c post m b epoch (Stream.inserted c (Split.inserted c epoch x) rs) fb q frame s₁ t .nil := by
  rw [Allows] at room
  obtain ⟨v,mid,g,go,done⟩ := endpoint_runs limit compareTime old cursor current_ room.1 3 rd ptr
    arg degree_ positive onSplit
  have read := mask_keep _ _ _ _ (done.state.archive.reads _ _ (done.state.payload _ _ rd))
  obtain ⟨u,advance_,same,after⟩ := Renew.advance_runs (v:=v) done.cursor read rfl (fun _ => rfl)
  have step : Progress c mid m g epoch (Split.inserted c epoch x) fb q frame s₁ u (row 0) := by
    refine ⟨?_,done.resume,?_,done.pins.trans ⟨same.kept _ (by decide),same.kept _ (by decide)⟩,
      (advance_degree done.cursor read advance_).trans done.degree_,done.assets,?_,done.previous⟩
    · rw [same.heap,same.kept _ (by decide)];exact done.state
    · rw [same.kept _ (by decide)];exact after
    · rw [same.heap];exact done.descriptors
  have d : u.reg degreeSlot=.scalar ((degree mid.exponent:ℕ):ℝ) := by
    rw [step.degree_,degree_,step.resume.exponent]
  have pos : 0<degree mid.exponent := by rw [step.resume.exponent];exact positive
  obtain ⟨t,post,b,last,fin⟩ := loop_runs limit compareTime step.state step.cursor
    ((current_.more _).transfer step.resume) (step.resume.born _ _ _ input)
    (room.2.transfer step.resume) d pos onSplit
  have full := Routine.seq_runs (high 6) go (Routine.seq_runs (high 6) advance_ last)
  obtain ⟨eq,time⟩ := Feed.same_keys step.resume (Split.inserted c epoch x) rs
  rw [eq] at fin
  have size := go.output_size
  have low := advance_.output_size
  refine ⟨t,post,b,full.mono ?_ ?_,step.trans fin⟩
  · unfold suffixBill bill;rw [time]
  · unfold suffixSize growth
    rw [time]
    unfold space at *
    omega

theorem suffix_same (cont : Buckets.Continuation c post q q fb) (N M) (x : Leaf) (rs) (epoch) :
    suffixBill N M post epoch x rs=suffixBill N M c epoch x rs ∧
      suffixSize post epoch x rs=suffixSize c epoch x rs ∧
      Stream.inserted post (Split.inserted post epoch x) rs=Stream.inserted c (Split.inserted c epoch x) rs := by
  obtain ⟨eq,time⟩ := Feed.constant cont x epoch
  obtain ⟨out,k⟩ := Feed.same_keys cont (Split.inserted c epoch x) rs
  unfold suffixBill suffixSize fee directTime Seek.bound ascentTime Rise.price space Rise.cap bill growth
  rw [eq,time,out,k];exact ⟨rfl,rfl,rfl⟩

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
