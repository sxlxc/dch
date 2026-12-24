module

public import DCH.Hull.ChartBucketRisePatchPortRoomBatch
import Mathlib.Tactic

/-! A fitting command is precisely one whose symbolic endpoint insertions emit no split records, at any height. -/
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

theorem next_events {child_ : Carry.Results height} (c : Config) (x : Leaf)
    (p : ℕ) (nodeX : Tier (height+1))
    (one : child_.events=[] → ∃y,child_.result=.one y) :
    (Carry.next c x p height nodeX child_).events=[] ↔ child_.events=[] := by
  constructor
  · intro clear
    unfold Carry.next at clear
    cases e : (Carry.fixPage c x height nodeX child_).ret with
    | one => rw [e] at clear;exact clear
    | two => rw [e] at clear;cases clear
  · intro clear
    obtain ⟨y,eq⟩ := one clear
    simp only [Carry.next,Carry.fixPage,eq,BTree.Growth.map,Sentinels.Symbolic.Store.repair,
      Sentinels.Symbolic.attach,clear]

theorem nonempty_split (c : Config) (x : Leaf) (base p : ℕ) (nodeX : Tier (height+1)) :
    let child_ := Carry.growth c x base p (height+1) nodeX
    child_.events=[] → ∃y,child_.result=.one y := by
  dsimp only
  rw [Carry.growth_succ,Carry.next]
  cases e : (Carry.fixPage c x height nodeX
      (Carry.growth c x base nodeX.1 height (Carry.child c x height nodeX))).ret with
  | one => exact fun _ => ⟨_,rfl⟩
  | two => intro h;cases h

theorem bottom_events (c : Config) (epoch : Epoch) (x : Leaf) (p : ℕ) (z : Parent) :
    (Carry.growth c x epoch.tree.fresh p 1 z).events=[] ↔
      order c x 1 z=.eq ∨ z.2.arity<2*degree c.exponent := by
  by_cases hit : order c x 1 z=.eq
  · have dec := hit
    rw [order_node,order_leaf] at dec
    simp only [Carry.growth,Carry.grow,Sentinels.Symbolic.growWrites,dec,Sentinels.Symbolic.initial,
      BTree.Growth.map,Sentinels.Symbolic.Store.repair,Sentinels.Symbolic.attach,hit,true_or]
  · have batch := local_batch (epoch:=epoch) p rfl hit
    by_cases room : z.2.arity<2*degree c.exponent
    · obtain ⟨l,fit_,_⟩ := single epoch x (order c x 1 z) room
      rw [fit_] at batch
      simp only [Carry.growth,Carry.grow,batch,Sentinels.Symbolic.attach,room,or_true]
    · obtain ⟨l,r,full⟩ := Up.pair epoch x (order c x 1 z) (Nat.le_of_not_lt room)
      rw [full] at batch
      simp [Carry.growth,Carry.grow,batch,Sentinels.Symbolic.attach,room,hit]

end InPlacePort

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
