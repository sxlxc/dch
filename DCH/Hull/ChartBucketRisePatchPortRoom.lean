module

public import DCH.Hull.ChartBucketRisePatchPortUnifiedCommand
import Mathlib.Tactic

/-! Derive the split test from arity alone on a single page, including duplicate keys. -/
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

theorem width_after (c : Config) (x : Leaf)
    (root_ : epoch.tree.root=.live 1 z)
    (room : z.2.arity<2*degree c.exponent) :
    ∃y : Parent,(Split.inserted c epoch x).tree.root=.live 1 y ∧ y.2.arity≤z.2.arity+1 := by
  by_cases hit : order c x 1 z=.eq
  · rw [order_node,order_leaf] at hit
    simp only [Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,root_,
      Sentinels.Symbolic.growWrites,hit,Sentinels.Symbolic.initial,BTree.Growth.map,
      Sentinels.Symbolic.Store.repair,Sentinels.Symbolic.attach]
    exact ⟨_,rfl,Nat.le_succ _⟩
  · obtain ⟨l,fit_,arity⟩ := single epoch x (order c x 1 z) room
    have batch := local_batch (epoch:=epoch) epoch.tree.fresh rfl hit
    rw [fit_] at batch
    simp only [Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,
      root_,batch,Sentinels.Symbolic.attach]
    exact ⟨_,rfl,arity.le⟩

theorem allows_flat (root_ : epoch.tree.root=.live 1 z)
    (room : z.2.arity+xs.length≤2*degree c.exponent) : Allows c epoch xs := by
  induction xs generalizing epoch z with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at room
    have one : z.2.arity<2*degree c.exponent := by omega
    obtain ⟨y,after,width_⟩ := width_after c x root_ one
    refine ⟨?_,ih after (by omega)⟩
    intro n t ptr
    have same := ptr.symm.trans root_
    obtain rfl := Nat.succ.inj (Sentinels.Symbolic.Root.live.inj same).1
    obtain rfl := eq_of_heq (Sentinels.Symbolic.Root.live.inj same).2
    exact Or.inr one

theorem count_endpoints (rs : List Sentinels.Symbolic.Report) :
    (endpoints rs).length=2*rs.length := by
  induction rs with
  | nil => rfl
  | cons rep rs ih =>
    change (endpoints rs).length+2=2*(rs.length+1)
    omega

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
