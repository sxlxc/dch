module

public import DCH.Hull.ChartBucketRisePatchCascadePublishIsolate
import Mathlib.Tactic

/-! Recover parent routing and editability from physical cell bindings, allocation counts and the staged child catalogues. -/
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

theorem named_canonical {pg : Sentinels.Symbolic.Page (Tier n)}
    (valid : Well n G pg) (c : Config) (page : ℕ→ℕ) :
    NavigationTraversal.Canonical (Page.named c.tag (location page n) pg) := by
  induction valid with
  | tip => exact .tip _
  | link _ _ il ir =>
    simpa only [Sentinels.Symbolic.Page.link,Page.named,Page.link,Page.low_named,Page.high_named] using
      NavigationTraversal.Canonical.link il ir

/-- The physical facts needed at a parent, without any assumptions about
the contents of a child or the validity of the new symbolic path. -/
structure Metadata (h : Rows 6) (page : ℕ→ℕ) (tag : Point→ℕ)
    (n : ℕ) (t : Tier (n+2)) (a : Layout) : Prop where
  ordinary : a.ordinary.length≤1+12*t.2.arity
  history : a.history.length≤4+6*(3*t.2.arity+1)
  length : a.children.length=t.2.arity
  distinct : (a.children.map Cell.descriptor).Nodup
  pointers : List.Forall₂ (fun (cell : Cell) (e : Element) =>
    Held (Arena.project h) e.data 3 (.ptr cell.descriptor)) a.children
    (PageCollectMachine.items (Page.named tag (location page (n+1)) t.2.dir))

theorem labels_of {entries_ : List Element}
    (ptr : List.Forall₂ (fun (cell : Cell) (e : Element) =>
      Held (Arena.project h) e.data 3 (.ptr cell.descriptor)) cs entries_)
    (mem : ∀e∈entries_,∃i,c.active i ∧ e.data=c.page i) :
    List.Forall₂ (Label c h) cs entries_ := by
  induction ptr with
  | nil => exact .nil
  | cons head _ ih =>
    exact .cons ⟨head,mem _ List.mem_cons_self⟩
      (ih (fun e hit => mem e (List.mem_cons_of_mem _ hit)))

theorem Metadata.data
    (counts_ : Metadata h c.page c.tag height parent (layout_ parent.1))
    (reserve : Reserved c m h (c.page parent.1) (layout_ parent.1))
    (payload : Preserves source h)
    (limit : ∀i,c.active i → i<first)
    (mem : Member ids (height+1) parent)
    (design : Zoning c m h source ids layout_ marks)
    (cache : Cached g₀ (height+2) parent)
    (nd : (nodes (height+2) parent).Nodup)
    (child_ : ∀e∈parent.2.dir.items,BuiltIn c m h source fb ids layout_ marks height e.data) :
    Data c m h source fb first height parent (layout_ parent.1) := by
  rw [Cached] at cache
  rw [Member] at mem
  have young : Well (height+1) (fun z => z.1<first ∧ c.active z.1) parent.2.dir := by
    apply well_map cache.2
    intro e _ hit
    have active := design.active _ (mem.2 _ hit).top
    exact ⟨limit _ active,active⟩
  refine ⟨design.active _ mem.1,reserve,counts_.ordinary,counts_.history,counts_.length,counts_.distinct,
    ?_,young,fun pg => named_canonical cache.2 c pg,?_⟩
  · intro i row rd
    apply Eq.trans ((layout_ parent.1).outside _ h _) (payload i row rd)
    intro hit
    exact Finset.disjoint_left.mp design.payload
      (one_zone mem.1 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit))) (Finmap.mem_of_lookup_eq_some rd)
  intro pg agree
  simp only [namedStore,Sentinels.Symbolic.RecordKeys.Store.named,agree_layer young agree]
  refine edges_under ?_ (fun _ _ rd => rd) ?_
  · apply labels_of counts_.pointers
    intro elem hit
    obtain ⟨e,he,rfl⟩ := identify_child (c:=c) cache.2 hit
    exact ⟨e.data.1,design.active _ (mem.2 _ he).top,rfl⟩
  · intro elem hit
    obtain ⟨e,he,rfl⟩ := identify_child (c:=c) cache.2 hit
    have apart : OffBranch c ids layout_ marks (zone c layout_ marks parent.1) height e.data :=
      ⟨one_zone mem.1,Zones_child design nd he mem.1⟩
    have visible := isolate_root (well_item cache.2 he) (staged_child nd he)
      (mem.2 _ he) (child_ _ he) design apart
    apply visible.more
    unfold masked
    rw [kept_eq]
    exact hide (mask_subset (fun _ hit => Finset.mem_insert_of_mem hit) h) _

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
