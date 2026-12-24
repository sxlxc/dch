module

public import DCH.Hull.ChartBucketRisePatchPortSaved
import Mathlib.Tactic

/-! Account for advancing the command cursor, including the terminating test, against the symbolic key clock. -/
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

def body (onSplit : Local) := Routine.seq (high 6) (pair onSplit) (Renew.advance.code (high 6))
def test : Comparison Renew.width := .equal (high 6) (high 5)
def loop (onSplit : Local) := Routine.repeatWhile test (high 6) (body onSplit)
def program (onSplit : Local) :=
  Routine.seq (high 6) (Renew.begin_.code (high 6)) (loop onSplit)
def rate (N M : ℕ) := Seek.factor N+31044+Seek.base+M+66500
def bill (N M : ℕ) (c : Config) (epoch : Epoch) (rs : List Sentinels.Symbolic.Report) :=
  rate N M*(Renew.keys c epoch rs).time
def growth (c : Config) (epoch : Epoch) (rs : List Sentinels.Symbolic.Report) :=
  112*(Renew.keys c epoch rs).time

theorem account (N M : ℕ) (c : Config) (epoch : Epoch) (rep : Sentinels.Symbolic.Report)
    (rs : List Sentinels.Symbolic.Report) :
    debit N M c epoch rep+6+2+bill N M c (Feed.next c epoch rep) rs≤bill N M c epoch (rep::rs) ∧
    peakCost c epoch rep+growth c (Feed.next c epoch rep) rs≤growth c epoch (rep::rs) := by
  have eq : (Renew.keys c epoch (rep::rs)).time =
      keyTime c epoch rep.lo+(keyTime c (Split.inserted c epoch rep.lo) rep.hi+
        (Renew.keys c (Feed.next c epoch rep) rs).time+1)+1 := rfl
  unfold bill growth debit fee directTime Seek.bound ascentTime Rise.price peakCost space Rise.cap
  rw [eq]
  have bounds : Seek.factor N+31044≤rate N M := by unfold rate;omega
  have low := Nat.mul_le_mul_right (keyTime c epoch rep.lo) bounds
  have high := Nat.mul_le_mul_right (keyTime c (Split.inserted c epoch rep.lo) rep.hi) bounds
  have cap : Seek.base+M+66500≤rate N M := by unfold rate;omega
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
  omega

theorem body_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (old : Endpoint c m s₁.heap frame epoch fb q w)
    (cursor : Cursor c w (.ptr j) s₁)
    (current_ : Current c epoch)
    (lo : Fits c epoch rep.lo) (hi : Fits c (Split.inserted c epoch rep.lo) rep.hi)
    (rd : q.lookup j=some row)
    (keys : PairAt q fb c.tag (row 2) (row 3) (Key.named c.tag rep.lo) (Key.named c.tag rep.hi))
    (degree_ : s₁.reg degreeSlot=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (onSplit : Local) :
    ∃t post b,(body onSplit).Runs s₁ t (debit N M c epoch rep+6) (s₁.size+peakCost c epoch rep) ∧
      Progress c post m b epoch (Feed.next c epoch rep) fb q frame s₁ t (row 0) := by
  obtain ⟨v,post,b,go,done⟩ := pair_runs limit compareTime old cursor current_ lo hi rd keys degree_
    positive onSplit
  have read := mask_keep _ _ _ _ (done.state.archive.reads _ _ (done.state.payload _ _ rd))
  obtain ⟨u,advance_,same,after⟩ := Renew.advance_runs (v:=v) done.cursor read rfl (fun _ => rfl)
  have full := Routine.seq_runs (high 6) go advance_
  refine ⟨u,post,b,full.mono (by omega) (max_le le_rfl go.output_size),?_,done.resume,?_,
    done.pins.trans ⟨same.kept _ (by decide),same.kept _ (by decide)⟩,
    (advance_degree done.cursor read advance_).trans done.degree_,done.assets,?_,done.previous⟩
  · rw [same.heap,same.kept _ (by decide)];exact done.state
  · rw [same.kept _ (by decide)];exact after
  · rw [same.heap];exact done.descriptors

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
