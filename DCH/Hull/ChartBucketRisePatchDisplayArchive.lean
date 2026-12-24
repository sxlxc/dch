module

public import DCH.Hull.ChartBucketRisePatchDisplayExtent
import Mathlib.Tactic

/-! Package the query and update directories with active extent coverage, independent of the height of the root. -/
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

open NavigationTraversal (Canonical)
open Patch (slotsFor mapped)
open PageResidentMachine (item)

variable {tX : Tier n}

theorem well_item {ok : Tier n → Prop} {pg : Sentinels.Symbolic.Page (Tier n)}
    (good : Well n ok pg) {e : Sentinels.Symbolic.Item (Tier n)} (mem : e∈pg.items) :
    ok e.data := by
  induction good with
  | tip valid =>
    obtain rfl := List.mem_singleton.mp mem
    cases n <;> exact valid
  | link _ _ il ir => exact (List.mem_append.mp mem).elim il ir

def LeafHeaders (c : Config) (m : Fleet) (own h : Rows 6) (out : Epoch) :=
  ∀i,c.active i → (out.tree.extents i).height=0 →
    sideWord h (m (c.page i)).header=sideWord own (m (c.page i)).header

theorem Display.extent
    (ready : Display c m (mask h (images c m)) fb n tX w)
    (cached : Cached out.tree.extents n tX)
    (archive : Archive c own m epoch q fb)
    (joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (pub : Public c h) (saved : LeafHeaders c m own h out)
    (node : i∈Sentinels.Symbolic.nodes n tX) :
    Enrol.Extent c.tag h (frozen c m h) fb (m (c.page i)).header (out.tree.extents i) := by
  induction n generalizing w with
  | zero =>
    obtain rfl := List.mem_singleton.mp node
    rw [Display] at ready
    have eq : out.tree.extents tX.1=Sentinels.Symbolic.self 0 tX := cached
    rw [eq]
    exact leaf_site archive ready.2 joint pub (saved _ ready.2.live (by rw [eq];rfl))
  | succ n ih =>
    rw [Display] at ready
    rw [Cached] at cached
    rcases List.mem_cons.mp node with rfl|mem
    · obtain ⟨_,_,page⟩ := ready.2.1
      have eq : out.tree.extents tX.1=Sentinels.Symbolic.self (n+1) tX := cached.1
      rw [eq]
      exact restore_extent (c:=c) (m:=m) (page.site (closed joint pub))
    · obtain ⟨e,hit,sub⟩ := List.mem_flatMap.mp mem
      obtain ⟨_,child⟩ := ready.2.2 _ hit
      exact ih child (well_item cached.2 hit) sub

theorem Display.archive
    (ready : Display c m (mask h (images c m)) fb n tX w)
    (cached : Cached out.tree.extents n tX)
    (old : Archive c own m epoch q fb)
    (joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (pub : Public c h) (saved : LeafHeaders c m own h out)
    (all_ : ∀i,c.active i → i∈Sentinels.Symbolic.nodes n tX)
    (eq : out.tree.root=.live n tX)
    (ptr : c.root=.ptr (c.page (Sentinels.Symbolic.self n tX).addr))
    (same : out.db=epoch.db)
    (payload : Catalog c (frozen c m h) out fb) :
    Archive c h m out (frozen c m h) fb ∧ Stream.Stable c h m out fb w := by
  obtain ⟨route_,stable_⟩ := ready.directories (closed joint pub) ptr eq
  have route : Routing c h m out := by
    obtain ⟨r,dir,keep,off⟩ := route_.rows
    exact ⟨⟨r,dir,fun _ _ rd => NavigationSpliceRepack.projected (mask_keep _ _) _ _ (keep _ _ rd),off⟩,
      route_.active⟩
  have stable : Stream.Stable c h m out fb w := by
    obtain ⟨d,idx,keep,off⟩ := stable_.footprint
    exact ⟨d,idx,fun _ _ rd => mask_keep _ _ _ _ (keep _ _ rd),off⟩
  refine ⟨⟨⟨route,?_,?_,?_,?_,?_⟩,?_,old.fallback,mask_keep _ _,?_,payload,?_⟩,stable⟩
  · rw [same];exact joint
  · rw [same];exact old.index.aligned
  · rw [same];exact old.index.valid
  · rw [same];exact old.index.distinct
  · rw [same];exact old.index.bound
  · rw [same];exact old.dense
  · rw [frozen,mask_keys];exact Finset.sdiff_disjoint
  · exact fun i active => ready.extent cached old joint pub saved (all_ i active)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
