module

public import DCH.Hull.ChartBucketRisePatchStockPointers
import Mathlib.Tactic

/-! Reconstruct each ancestor's full data, child references and in-place directory in the heap returned to the caller. -/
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

open Patch (Shell Ports Mutation Foot Pin)
open HierarchySeekMachine.Headers (Managed)
open HierarchySeekMachine (frameRow)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept)
open Carry (location)
open scoped Classical

variable {f_ : Shell} {pin_ pin' : Ports} {A' R₀ : Finset ℕ} {stack : List Record}
    {ptr tail : Word} {base heap : Rows 4} {cursor : Word}
    {src_ : Item ℕ → Ports → ℕ → Prop} {slots : ℕ→ℕ} {elem : Item ℕ}

local notation "paths" => Seek.frames

variable {trash : List ℕ} {frame_ : Record}

open Carry (key growth grow fixPage cost)
variable {child_ : Tier (height+1)} {first : ℕ}

variable {changed_ remaining above : Finset ℕ}

open Merger.Physical.BridgeCode (set assign)
open HierarchySeekMachine (flagWord)
variable {n₀ : ℕ} {origin updated : Tier (n₀+1)} {finalTree : Tier (height+1)}

variable {final_ : Finset ℕ} {marker_ : ℕ}

variable {before mid afterW : Seek.Full} {extra : Fin 16→Word} {ids : Finset ℕ} {layout_ : ℕ→Layout}
local notation "ξ" => NavigationRoute.port
open Registry.Native (fresh fresh_free)

open NavigationPublishSplit (Published available)
open NavigationSpliceRepack (localized projectedCore hide projected no_alias)
open NavigationChildren (start)
open PageEditMachine (Ref)

variable {cut : Finset ℕ}

variable {N M : ℕ}

variable {stop dst' : Up.Wide}

variable {barrier slice : Finset ℕ}

inductive Restored (c : Config) (m : Fleet) (fb : Row) (k source : Rows 6)
    (first : ℕ) (layout_ : ℕ→Layout) (x : Leaf) :
    (n : ℕ) → Tier (n+1) → Tier (n+1) → (height : ℕ) → Tier (height+1) → Tier (height+1) → Prop
  | root {n : ℕ} {t y : Tier (n+1)} :
      Restored c m fb k source first layout_ x n t y n t y
  | up {n height : ℕ} {parent : Tier (n+2)} {z : Tier (n+1)} {t y : Tier (height+1)}
      (same : (Carry.child c x (n+1) parent).1=z.1)
      (active : Racked c m k fb n (updatedParent c x n parent z) (layout_ parent.1))
      (data : Data c m k source fb first n (updatedParent c x n parent z) (layout_ parent.1))
      (rest : Restored c m fb k source first layout_ x (n+1) parent (updatedParent c x n parent z) height t y) :
      Restored c m fb k source first layout_ x n (Carry.child c x (n+1) parent) z height t y

theorem Unwound.restore {y : Tier (height+1)}
    (trace : Unwound c m fb k layout_ x n₀ origin updated height finalTree y)
    (layers : Layer c m own source epoch fb ids layout_ height finalTree)
    (ptr_ : Pointers c own k) (payload : Preserves source k) :
    Layer c m own source epoch fb ids layout_ n₀ origin ∧
      Restored c m fb k source epoch.tree.fresh layout_ x n₀ origin updated height finalTree y := by
  induction trace with
  | root => exact ⟨layers,.root⟩
  | up same active _ ih =>
    obtain ⟨layer,rest⟩ := ih layers
    rw [Layer] at layer
    exact ⟨(retrace (Sentinels.Symbolic.powers c.tag) x layer.2.2.2 []).1,
      .up same active (active.data layer.2.2.1 same ptr_ payload) rest⟩

structure FitReturn (c post : Config) (m b : Fleet) (own frame source : Rows 6) (epoch : Epoch)
    (fb : Row) (height : ℕ) (t y : Tier (height+1)) (layout_ : ℕ→Layout) (x : Leaf)
    (before mid : Seek.Full) (r : Splice) (u dst : Split.Log.Mem) (remaining : Finset ℕ) : Prop where
  ascended : Ascended c post m b own epoch fb height t y layout_ x before mid r u dst remaining
  reclaimed : Reclaimed c own frame source epoch x (bottom c x height t) layout_ remaining before.heap dst.heap
  pointers : Pointers c own (mask dst.heap frame.keys)
  restored : let z := bottom c x height t
    ∃v l trash stack,Up.fit.Runs u v (Rise.price c epoch x) (u.size+Rise.cap c epoch x) ∧
      Suspended c v trash stack ∧
      trash.toFinset=mid.heap.keys\Insert.insert (fresh before.heap) before.heap.keys ∧
      BottomEdit c post b own epoch fb height t layout_ x mid r u v (remaining∪images c m) l ∧
      Preserves (mask (clean v.heap trash) (remaining∪surround before frame)) (mask dst.heap frame.keys) ∧
      Preserves (mask v.heap (remaining∪(mask mid.heap own.keys).keys)) (mask dst.heap frame.keys) ∧
      Restored c m fb (mask dst.heap frame.keys) source epoch.tree.fresh layout_ x 0 z (z.1,l) height t y

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
