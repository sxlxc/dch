module

public import DCH.Hull.ChartBucketRisePatchCascadePublishResolvedNames
import Mathlib.Tactic

/-! Inputs at one ancestor after the stack frame has been decoded. -/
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

variable {labels' : Finset ℕ} {layouts : ℕ→Layout} {numbers : ℕ→ℕ}
    {E F B : Finset ℕ} {gr' : Carry.Results (height+1)}

variable {pg : ℕ→ℕ} {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
open Split.Log (Raw Region)

structure AtParent (c post P : Config) (m b b' : Fleet) (own frame source : Rows 6) (epoch : Epoch)
    (fb : Row) (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (A B : Finset ℕ)
    (h : Rows 6) (labels : Finset ℕ) (layout' : ℕ→Layout) (marks' : ℕ→ℕ)
    (remaining above E F : Finset ℕ) (height : ℕ) (parent : Tier (height+2)) (x : Leaf)
    (pg : ℕ→ℕ) (lhs rhs : Tier (height+1)) : Prop where
  active : March c post P m b b' own frame source epoch fb ids layout_ marks A B h labels layout' marks' remaining E height
    (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent))
  old : OwnedTree c m own source epoch fb ids layout_ marks (height+1) parent
  limit : ∀i,c.active i → i<epoch.tree.fresh
  clear : Leeway c ids layout_ marks x A (height+1) parent
  prior : above⊆remaining
  off : c.page parent.1∉above
  blocked : c.page parent.1∈remaining
  block : c.page parent.1∈A
  sub : F⊆B
  inside : ((layout_ parent.1).mask (c.page parent.1)).toFinset⊆B
  image : images P b'⊆F
  occupied : post.area b⊆h.keys
  addr : ∀i,c.active i → P.page i=c.page i
  slot_ : b' (c.page parent.1)=m (c.page parent.1)
  tag : P.tag=c.tag
  pair : (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs
  names : ∀i∈labels,P.page i=pg i

variable (site : AtParent c post P m b b' own frame source epoch fb ids layout_ marks A B u.heap labels
      layout' marks' remaining above E F height parent x pg lhs rhs)
include site

theorem AtParent.lower :
    parent.1∈labels ∧ layout' parent.1=layout_ parent.1 ∧ P.page parent.1=c.page parent.1 := by
  have layer := site.old.layout
  rw [Layer] at layer
  exact ⟨(site.active.roster _).mpr (.inl layer.1),(site.active.upper _ layer.1 site.blocked).1,
    site.addr _ layer.2.2.1.active⟩

theorem AtParent.named :
    ((namedStore c c.page (height+1) parent).repair (degree c.exponent) (namedFocus c c.page x (height+1) parent)
      (.two (key c pg (height+1) lhs) (key c pg (height+1) rhs))).ret=
    (fixPage c x (height+1) parent (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent))).ret.map
      (Sentinels.Symbolic.RecordKeys.Store.named c.tag (location P.page (height+1))) := by
  have layer := site.old.layout
  rw [Layer] at layer
  exact repaired_names layer.2.2.1 site.addr site.pair site.active.pieces site.names

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
