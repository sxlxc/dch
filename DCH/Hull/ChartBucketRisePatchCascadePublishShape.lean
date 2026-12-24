module

public import DCH.Hull.ChartBucketRisePatchCascadePublishStarting
import Mathlib.Tactic

/-! Combine the two modified subtrees with the surviving children under a physical split. -/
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


namespace Publish
open Sentinels.Symbolic (nodes powers self writeRoots publish)
open SymbolicPath (cache_map contexts well_map cluster cluster_middle)
variable {n : ℕ} {t : Tier n} {v₀ : Tier (n+1)}
  {G H : Tier n → Prop} {g₀ g₁ : ℕ→Sentinels.Symbolic.Site}
  {gr : Carry.Results n} {rows : List ℕ}
  {shelf : Sentinels.Symbolic.Store (Tier n)}

variable {batch : Sentinels.Symbolic.Batch n} {wr : List Sentinels.Symbolic.Site}
    {fresh_ addr : ℕ} {valid : List ℕ}

variable {hasRoot : Bool} {requested : List ℕ} {marks : ℕ→ℕ}

variable {labels : Finset ℕ} {layout' : ℕ→Layout} {marks' : ℕ→ℕ}

variable {E F : Finset ℕ} {top : Bool}

theorem Scaffold.more
    (sc : Scaffold post P b' h fb ids layout_ marks top height nodeX) (keep : Preserves h k) :
    Scaffold post P b' k fb ids layout_ marks top height nodeX := by
  induction height generalizing top with
  | zero => exact Bottom.more sc (hide keep _)
  | succ n ih =>
    rw [Scaffold] at sc ⊢
    have counts_ := sc.1
    exact ⟨⟨counts_.ordinary,counts_.history,counts_.length,counts_.distinct,
      counts_.pointers.imp (fun _ _ read => read.mono (NavigationSpliceRepack.projected keep))⟩,
      sc.2.1.more (hide keep _),fun _ he => ih (sc.2.2 _ he)⟩

structure Shape (post P : Config) (b' : Fleet) (h : Rows 6) (fb : Row) (ids : Finset ℕ)
    (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (n : ℕ) (t : Tier (n+1)) : Prop where
  mem : Member ids n t
  sc : (nodes (n+1) t).Nodup → Scaffold post P b' h fb ids layout_ marks false n t

theorem Shape.more (subtree : Shape post P b' h fb ids layout_ marks n v₀) (keep : Preserves h k) :
    Shape post P b' k fb ids layout_ marks n v₀ :=
  ⟨subtree.mem,fun nd => (subtree.sc nd).more keep⟩

theorem Shape.transfer (subtree : Shape post P b' (mask h E) fb ids layout_ marks n v₀)
    (step : Rewrite P h k ids labels layout_ layout' marks marks' A remaining)
    (larger : ids⊆labels)
    (away : ∀i∈nodes (n+1) v₀,i∈ids → i∈remaining)
    (keep : Preserves (mask h E) (mask k F)) :
    Shape post P b' (mask k F) fb labels layout' marks' n v₀ :=
  ⟨subtree.mem.expand larger,fun nd => (subtree.sc nd).transfer subtree.mem step away keep⟩

theorem shape_parent
    (current : ParentPage P.tag fb (mask h A) (P.page parent.1) (layout_ parent.1)
      (namedStore P P.page (height+1) parent))
    (ledger_ : Ledger post P b b' h frame source ids layout_ marks)
    (mi : parent.1∈ids)
    (blocked : images P b'⊆A)
    (below : Well (height+1) (Shape post P b' (mask h A) fb ids layout_ marks height) parent.2.dir) :
    Shape post P b' (mask h A) fb ids layout_ marks (height+1) parent := by
  have member : Member ids (height+1) parent := ⟨mi,fun _ hit => (well_item below hit).mem⟩
  exact ⟨member,fun nd => current.assemble ledger_ member nd blocked
    (fun _ hit => (well_item below hit).sc (staged_child nd hit))⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
