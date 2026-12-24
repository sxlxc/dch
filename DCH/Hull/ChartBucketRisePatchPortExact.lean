module

public import DCH.Hull.ChartBucketRisePatchPortEvents
import Mathlib.Tactic

/-! Reduce the fitting execution condition to the list of split notifications in the paper's endpoint trace. -/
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

theorem tree_events (c : Config) (epoch : Epoch) (x : Leaf) (p : ℕ) (nodeX : Tier (height+1)) :
    (Carry.growth c x epoch.tree.fresh p (height+1) nodeX).events=[] ↔
      order c x (height+1) nodeX=.eq ∨ (bottom c x height nodeX).2.arity<2*degree c.exponent := by
  induction height generalizing p with
  | zero => exact bottom_events c epoch x p nodeX
  | succ k ih =>
    rw [Carry.growth_succ,next_events c x p nodeX (nonempty_split c x epoch.tree.fresh nodeX.1 (Carry.child c x (k+1) nodeX)),order_node,bottom]
    exact ih _ _

theorem fit_events (c : Config) (epoch : Epoch) (x : Leaf) :
    Fits c epoch x ↔ (Split.changed c epoch x).events=[] := by
  cases root_ : epoch.tree.root with
  | empty =>
    simp [Fits,Split.changed,Sentinels.Symbolic.put,root_]
  | live n t =>
    cases n with
    | zero =>
      have fit_ : Fits c epoch x := by intro k v ptr;rw [root_] at ptr;cases ptr
      simp only [Split.changed,Sentinels.Symbolic.put,root_,Sentinels.Symbolic.growWrites,
        Sentinels.Symbolic.initial,fit_,true_iff]
      split <;> rfl
    | succ k =>
      have eq : (Split.changed c epoch x).events=
          (Carry.growth c x epoch.tree.fresh epoch.tree.fresh (k+1) t).events := by
        simp only [Split.changed,Sentinels.Symbolic.put,root_]
        rfl
      rw [eq,tree_events]
      refine ⟨fun room => room _ _ root_,?_⟩
      intro room m v ptr
      have same := ptr.symm.trans root_
      obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj same).1
      obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj same).2
      exact room

def splitRecords (c : Config) (epoch : Epoch) : List Leaf → List Sentinels.Symbolic.Event
  | [] => []
  | x::xs => (Split.changed c epoch x).events.reverse ++ splitRecords c (Split.inserted c epoch x) xs

theorem allows_iff (c : Config) (epoch : Epoch) (xs : List Leaf) :
    Allows c epoch xs ↔ splitRecords c epoch xs=[] := by
  induction xs generalizing epoch with
  | nil => simp [Allows,splitRecords]
  | cons x xs ih => simp [Allows,splitRecords,fit_events,ih]

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
