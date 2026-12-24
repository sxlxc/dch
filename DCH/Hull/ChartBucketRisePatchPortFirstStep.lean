module

public import DCH.Hull.ChartBucketRisePatchPortFirstConstruct
import Mathlib.Tactic

/-! Start the insertion loop at the remaining reports, accounting for the first pair only once. -/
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

def firstStep : Renew.Prog := .seq (high 6) Feed.construct Feed.skipFirst

theorem firstStep_runs (union : s₁.heap=own ∪ frame)
    (dis : own.Disjoint frame) (old : Archive c own m epoch q fb)
    (empty : epoch.tree.root=.empty) (initial : epoch.tree.fresh=0) (blank : c.pages=∅)
    (logical : Stream.Legal c epoch gone ticket (rep::rs))
    (born : Stream.Input c q fb ticket (s₁.reg (high 0)) (rep::rs))
    (arg : s₁.reg (high 0)=.ptr i) (rd : q.lookup i=some row) :
    ∃t post b,firstStep.Runs s₁ t 41450 (s₁.size+86) ∧
      Progress c post m b epoch (Feed.next c epoch rep) fb q frame s₁ t (row 0) := by
  obtain ⟨mid,post,b,a,make,stage,d,state⟩ := construct_runs s₁ union dis old empty initial blank logical born
  obtain ⟨u,first,same,cur⟩ := Renew.init mid stage.root
  rw [stage.pins.packet,arg] at cur
  have read : u.heap.lookup i=some row := by
    rw [same.heap]
    exact mask_keep _ _ _ _ (state.archive.reads _ _ (state.payload _ _ rd))
  obtain ⟨v,last,next,cursor⟩ := Renew.advance_runs (v:=u) cur read rfl (fun _ => rfl)
  have full := Routine.seq_runs (high 6) make (Routine.seq_runs (high 6) first last)
  have size : u.size=mid.size := congrArg (fun h => h.keys.card) same.heap
  have bound := make.output_size
  have pins (j) (hj : j≤3) := (next.kept j hj).trans (same.kept j hj)
  have eq : Stream.inserted post epoch [rep]=Feed.next c epoch rep := (Feed.same_keys stage.resume epoch [rep]).1
  refine ⟨v,post,b,full.mono (by decide) (by omega),?_,stage.resume,?_,
    stage.pins.trans ⟨pins _ (by decide),pins _ (by decide)⟩,
    (advance_degree cur read last).trans ((init_degree first).trans d),?_,?_,?_⟩
  · rw [next.heap,same.heap,pins 2 (by decide),←eq];exact state
  · rw [pins 2 (by decide)];exact cursor
  · rw [←eq];exact stage.potential
  · rw [next.heap,same.heap];exact stage.descriptors
  · intro j hj
    have mem := old.index.joint.allocated _ hj
    simp [blank] at mem

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
