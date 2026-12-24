module

public import DCH.Hull.ChartBucketRisePatchCascadePublishDistinct
import Mathlib.Tactic

/-! Construct a higher-level page from the physical repack, using the actual bound on history rows and child order. -/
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

structure ParentPage (tag : Point→ℕ) (fb : Row) (heap : Rows 6) (p : ℕ) (a : Layout)
    (st : Entries) : Prop where
  ordinary : a.ordinary.length≤1+12*st.arity
  history : a.history.length≤4+6*(3*st.arity+1)
  length : a.children.length=st.arity
  links : Numeric.Pointers (Arena.project heap) a.children (PageCollectMachine.items st.dir)
  view_ : PageView heap fb tag p a st

theorem restrict_links {ys : List Element}
    (ptr : Numeric.Pointers (Arena.project h) cs ys)
    (view_ : ∀e∈ys,Bounds id slots fb c.tag (Arena.project (mask h A)) e) :
    Numeric.Pointers (Arena.project (mask h A)) cs ys := by
  induction ptr with
  | nil => exact .nil
  | cons hd _ ih =>
    exact .cons (restricted_link (c:=c) hd (NavigationSpliceRepack.projected (mask_keep _ _))
      (view_ _ List.mem_cons_self)) (ih (fun _ hit => view_ _ (List.mem_cons_of_mem _ hit)))

theorem parent_page {st : Entries} {ys : List Element}
    (now : Numeric.Duplex h fb c.tag p a st)
    (mark : marker h a.descriptor=some (.ptr i))
    (clear : Disjoint (envelope a p i) A)
    (links : Numeric.Pointers (Arena.project h) a.children ys)
    (items : PageCollectMachine.items st.dir=ys)
    (size : ys.length=st.arity)
    (ordinary : a.ordinary.length≤1+12*ys.length)
    (history : a.history.length≤4+6*NavigationTraversal.count st.dir)
    (view_ : ∀e∈ys,Bounds id (Carry.slot (Arena.project (mask h A))) fb c.tag (Arena.project (mask h A)) e) :
    ParentPage c.tag fb (mask h A) p a st := by
  have current : PageView h fb c.tag p a st := ⟨now.room,.inr now.numeric⟩
  have measured := NavigationCanonical.measured st.dir
  rw [items,size] at measured
  rw [size] at ordinary
  refine ⟨ordinary,by omega,links.length_eq.trans size,?_,current.move mark ?_ (mask_keep _ _) ?_⟩
  · rw [items];exact restrict_links (c:=c) links view_
  · exact fun _ hit => lookup_mask _ (Finset.disjoint_left.mp clear hit)
  · rw [items];exact view_

theorem ParentPage.assemble {top : Bool}
    (current : ParentPage P.tag fb (mask h A) (P.page parent.1) (layout_ parent.1)
      (namedStore P P.page (height+1) parent))
    (ledger_ : Ledger post P b b' h frame source ids layout_ marks)
    (member : Member ids (height+1) parent)
    (nd : (nodes (height+2) parent).Nodup)
    (blocked : images P b'⊆A)
    (below : ∀e∈parent.2.dir.items,
      Scaffold post P b' (mask h A) fb ids layout_ marks false height e.data) :
    Scaffold post P b' (mask h A) fb ids layout_ marks top (height+1) parent := by
  rw [Member] at member
  rw [Scaffold,mask_union,Finset.union_eq_left.mpr blocked]
  exact ⟨⟨current.ordinary,current.history,current.length,ledger_.distinct
    (fun _ hit => (member.2 _ hit).top) nd current.links,current.links⟩,.inl current.view_,below⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
