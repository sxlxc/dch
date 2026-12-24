module

public import DCH.Hull.ChartBucketRisePatchTrioRenew
import Mathlib.Tactic

/-! Membership in the internal-page set persists through every in-place ancestor repair. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

theorem Internal.housed
    (old : Layer c m h source epoch fb ids layout_ height nodeX)
    (inside : Internal i height nodeX) :
    Reserved c m h (c.page i) (layout_ i) := by
  induction height with
  | zero =>
    rw [Internal] at inside
    rw [inside]
    exact old.stored
  | succ n ih =>
    rw [Internal] at inside
    rcases inside with here|⟨e,mem,hit⟩
    · rw [here];exact old.stored
    rw [Layer] at old
    exact ih (well_item old.2.2.2 mem) hit

theorem Assigned.housed
    (cover : Assigned ids height nodeX)
    (old : Layer c m h source epoch fb ids layout_ height nodeX) :
    Housed c m h ids layout_ := fun _ hi => (cover _ hi).housed old

theorem Internal.lift {ok : Tier (height+1) → Prop}
    (well : Well (height+1) ok parent.2.dir)
    (step : Internal i height (Carry.child c x (height+1) parent) → Internal i height nodeX)
    (prior : Internal i (height+1) parent) :
    Internal i (height+1) (updatedParent c x height parent nodeX) := by
  obtain ⟨ls,rs,old,future⟩ := SymbolicPath.contexts c x (t:=parent) well
  have next : (updatedParent c x height parent nodeX).2.dir.items=
      ls++Sentinels.Symbolic.entry (height+1) nodeX::rs :=
    future (.tip (Sentinels.Symbolic.entry (height+1) nodeX))
  rw [Internal] at prior ⊢
  rcases prior with hit|⟨e,mem,hit⟩
  · exact Or.inl hit
  right
  rw [next]
  rw [old] at mem
  rcases List.mem_append.mp mem with l|r
  · exact ⟨e,List.mem_append_left _ l,hit⟩
  rcases List.mem_cons.mp r with rfl|r
  · exact ⟨_,List.mem_append_right _ List.mem_cons_self,step hit⟩
  exact ⟨e,List.mem_append_right _ (List.mem_cons_of_mem _ r),hit⟩

theorem Restored.internal
    (walk : Restored c m fb k source first layout_ x n₀ origin updated height nodeX yT)
    (cached : Cached epoch.tree.extents (height+1) nodeX) :
    Cached epoch.tree.extents (n₀+1) origin ∧
      ((Internal i n₀ origin → Internal i n₀ updated) → Internal i height nodeX → Internal i height yT) := by
  induction walk with
  | root => exact ⟨cached,id⟩
  | up _ _ _ _ ih =>
    obtain ⟨state,above⟩ := ih cached
    rw [Cached] at state
    exact ⟨(retrace (powers c.tag) x state.2 []).1,fun step => above (Internal.lift state.2 step)⟩

theorem FitReturn.assigned
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (cover : Assigned ids height nodeX) : Assigned ids height yT := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,walk⟩ := made.restored
  intro i hi
  exact (walk.internal (epoch:=epoch) (i:=i) state.layers.cached).2 id (cover i hi)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
