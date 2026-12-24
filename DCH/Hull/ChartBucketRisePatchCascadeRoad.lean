module

public import DCH.Hull.ChartBucketRisePatchCascadeLaunch
import Mathlib.Tactic

/-! A path can switch from pair propagation to in-place single-child repair at any ancestor. -/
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


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}

inductive Road (c : Config) (m : Fleet) (fb : Row) (h source : Rows 6) (layout_ : ℕ→Layout) (x : Leaf)
    (first : ℕ) (barrier : Finset ℕ) :
    (n : ℕ) → Tier (n+1) → ℕ → Finset ℕ → Finset ℕ → List Record →
      (height : ℕ) → Tier (height+1) → Prop
  | root {n : ℕ} {z : Tier (n+1)} {W} :
      Road c m fb h source layout_ x first barrier n z first W ∅ [] n z
  | up {n : ℕ} {parent : Tier (n+2)} {j : ℕ} {W R N : Finset ℕ} {fs : List Record}
      {height : ℕ} {t : Tier (height+1)} {final_ : Finset ℕ} {f p A src_}
      (data : Data c m h source fb first n parent (layout_ parent.1))
      (early : parent.1<first)
      (link : Held (Arena.project h) (c.page (Carry.child c x (n+1) parent).1)
        3 (.ptr (layout_ (Carry.child c x (n+1) parent).1).descriptor))
      (panel : Backed c m fb h x n parent (layout_ parent.1) f p A src_ W R N barrier)
      (regular : Stock c m fb h layout_ x first barrier (n+1) parent j (raised W A f) N fs height t final_)
      (rest : Road c m fb h source layout_ x first barrier (n+1) parent j
        (edited W (layout_ parent.1) (c.page parent.1)) N fs height t) :
      Road c m fb h source layout_ x first barrier n (Carry.child c x (n+1) parent) parent.1 W R
        (Carry.frame c x (n+1) parent::fs) height t

theorem Road.regular (road : Road c m fb h source layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree) :
    ∃final_,Stock c m fb h layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree final_ := by
  cases road with
  | root => exact ⟨_,.root⟩
  | up _ _ _ panel regular _ => exact ⟨_,.up panel regular⟩

theorem Road.ceiling (road : Road c m fb h source layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree) : j≤first := by
  cases road with
  | root => exact le_rfl
  | up _ early _ _ _ _ => exact early.le

theorem Road.staged (road : Road c m fb h source layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree)
    (keep : Preserves (mask h changed_) (clean u.heap trash)) :
    ∃final_,Stock c m fb (clean u.heap trash) layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree final_ := by
  obtain ⟨final_,table⟩ := road.regular
  exact ⟨final_,table.promote keep⟩


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
