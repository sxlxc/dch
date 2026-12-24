module

public import DCH.Hull.ChartBucketRisePatchFrame
import Mathlib.Tactic

/-! Show that the static parent frames match the exact search path. At height one the agenda follows directly from the existing representation invariant. -/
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

open HierarchySeekMachine (descent)

def pathFrames (c : Config) (x : Leaf) (n : ℕ) (t : Tier (n+1)) (stack : List Record) :=
  (descent (Key.named c.tag x) (n+1) (tree c (n+1) t) stack).2

theorem Path.trace
    (path : Path c m own source epoch fb ids layout_ x n₀ origin j stack height finalTree) :
    j=Up.parent epoch stack ∧ pathFrames c x n₀ origin stack=Seek.frames c x (height+1) finalTree := by
  induction path with
  | root => exact ⟨rfl,rfl⟩
  | @up n parent j fs _ _ _ _ _ _ _ ih =>
    exact ⟨rfl,(Up.step c x (n+1) parent fs).symm.trans ih.2⟩

theorem Levels.trace
    (levels : Levels c c m fb own c.page x epoch.tree.fresh n₀ origin j changed_ remaining stack height finalTree final_) :
    j=Up.parent epoch stack ∧ pathFrames c x n₀ origin stack=Seek.frames c x (height+1) finalTree := by
  induction levels with
  | root => exact ⟨rfl,rfl⟩
  | @up n parent j _ _ _ fs _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨rfl,(Up.step c x (n+1) parent fs).symm.trans ih.2⟩

theorem pathFrames_zero (c : Config) (x : Leaf) (z : Parent) (stack : List Record) :
    pathFrames c x 0 z stack=Up.call c x z::stack := Up.step c x 0 z stack

theorem agenda_of_levels
    (apart : let z := bottom c x height nodeX
      Separate c own source fb z (layout_ z.1) remaining)
    (levels : let z := bottom c x height nodeX
      Levels c c m fb own c.page x epoch.tree.fresh 0 z j (bottomRange c layout_ z)
        remaining stack height nodeX final_) :
    Agenda c m own source epoch fb height nodeX ids layout_ x remaining := by
  refine ⟨apart,?_⟩
  intro z j' fs path
  obtain ⟨p₁,fr₁⟩ := Path.trace path
  obtain ⟨p₂,fr₂⟩ := Levels.trace (epoch:=epoch) levels
  rw [pathFrames_zero] at fr₁ fr₂
  obtain rfl := (List.cons.inj (fr₁.trans fr₂.symm)).2
  rw [p₁,←p₂]
  exact ⟨final_,levels⟩

theorem root_agenda (state : Hierarchy c m own source epoch fb 0 z ids layout_) (x : Leaf) :
    Agenda c m own source epoch fb 0 z ids layout_ x ∅ := by
  have layer := state.layers
  rw [Layer] at layer
  have tab := layer.2.2.table
  apply agenda_of_levels _ (.root (n:=0))
  refine ⟨Finset.empty_subset _,?_,?_,fun _ _ => Finset.notMem_empty _⟩
  · rw [masked,mask_empty];exact tab.alignment
  · rw [masked,mask_empty];exact tab.keys

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
