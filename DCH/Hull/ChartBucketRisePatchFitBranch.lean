module

public import DCH.Hull.ChartBucketRisePatchFitZoneChild
import Mathlib.Tactic

/-! Derive complete readable and writable subtrees from page-local storage and the disjoint ownership invariant. -/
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

def BuiltIn (c : Config) (m : Fleet) (h source : Rows 6) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) :
    (height : ℕ) → Tier (height+1) → Prop
  | 0,z => LocalBottom c m (mask h (outsideZones c layout_ marks ids z.1)) source fb z (layout_ z.1)
  | n+1,t =>
    PageView (mask h (images c m)) fb c.tag (c.page t.1) (layout_ t.1)
      (namedStore c c.page (n+1) t) ∧
    ∀e∈t.2.dir.items,BuiltIn c m h source fb ids layout_ marks n e.data

/-- The very top only needs the patchable layout. It has no parent reading the
descriptor. A freshly paired root still has the independent
numeric directory produced by the packing routine. Every lower page retains
both directories in its own projected heap. A one-page tree has no ancestor
reading its cutoffs, so its usual writable-root representation suffices. -/
def Standing (c : Config) (m : Fleet) (h source : Rows 6) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) :
    (height : ℕ) → Tier (height+1) → Prop
  | 0,z => Writable c m (mask h (outsideZones c layout_ marks ids z.1)) source fb z (layout_ z.1)
  | n+1,t =>
    Room (mask h (images c m)) fb c.tag (c.page t.1) (layout_ t.1)
      (namedStore c c.page (n+1) t) ∧
    ∀e∈t.2.dir.items,BuiltIn c m h source fb ids layout_ marks n e.data

theorem BuiltIn.standing
    (strong : BuiltIn c m h source fb ids layout_ marks height nodeX) :
    Standing c m h source fb ids layout_ marks height nodeX := by
  cases height with
  | zero => exact strong.1
  | succ n =>
    rw [BuiltIn] at strong
    exact ⟨strong.1.room,strong.2⟩

structure Isolated (c : Config) (m : Fleet) (h source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (height : ℕ) (t : Tier (height+1)) : Prop where
  layer : Layer c m h source epoch fb ids layout_ height t
  display : ∃w,Display c m (mask h (images c m)) fb (height+1) t w
  bound : ReadyRoot c (mask h (images c m)) fb height t

structure OwnedTree (c : Config) (m : Fleet) (h source : Rows 6) (epoch : Epoch) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ)
    (height : ℕ) (t : Tier (height+1)) : Prop where
  layout : Layer c m h source epoch fb ids layout_ height t
  clean : SymbolicPath.Clean epoch height t
  stores : Standing c m h source fb ids layout_ marks height t
  links : ∀i∈nodes (height+1) t,LinkedHead c h i

theorem OwnedTree.child {e : Sentinels.Symbolic.Item (Tier (height+1))}
    (old : OwnedTree c m h source epoch fb ids layout_ marks (height+1) parent)
    (mem : e∈parent.2.dir.items) :
    OwnedTree c m h source epoch fb ids layout_ marks height e.data := by
  obtain ⟨layer,clean,view_,linked⟩ := old
  rw [Layer] at layer
  rw [Standing] at view_
  exact ⟨well_item layer.2.2.2 mem,clean.child mem,(view_.2 _ mem).standing,
    fun _ hi => linked _ (nodes_below mem _ hi)⟩

theorem OwnedTree.stored_child {e : Sentinels.Symbolic.Item (Tier (height+1))}
    (old : OwnedTree c m h source epoch fb ids layout_ marks (height+1) parent)
    (mem : e∈parent.2.dir.items) :
    BuiltIn c m h source fb ids layout_ marks height e.data := by
  have current := old.stores
  rw [Standing] at current
  exact current.2 _ mem

theorem OwnedTree.isolate
    (old : OwnedTree c m h source epoch fb ids layout_ marks height nodeX)
    (built : BuiltIn c m h source fb ids layout_ marks height nodeX)
    (design : Zoning c m h source ids layout_ marks)
    (joint : Joint c.registry c.extra c.pages c.page c.point h epoch.db.links m)
    (apart : OffBranch c ids layout_ marks A height nodeX) :
    Isolated c m (mask h A) source epoch fb ids layout_ height nodeX := by
  induction height generalizing A with
  | zero =>
    have layer := old.layout
    rw [Layer] at layer
    have plain := built
    rw [BuiltIn] at plain
    obtain ⟨tab,shown,bound⟩ := plain.more (fleet_headers (c:=c) joint (mask_keep _ _))
      (mask_subset (apart.sub layer.1) h)
    exact ⟨⟨layer.1,layer.2.1,tab⟩,shown,bound⟩
  | succ n ih =>
    have layer := old.layout
    have view_ := built
    rw [Layer] at layer
    rw [BuiltIn] at view_
    let p := c.page nodeX.1
    let a := layout_ nodeX.1
    let cell := zone c layout_ marks nodeX.1
    let k := mask h A
    have active := layer.2.2.1.active
    have held := design.reserve apart layer.1 (joint.allocated _ active) layer.2.2.1.stored
    have projected_ (e) (he : e∈nodeX.2.dir.items) :=
      ih (old.child he) (old.stored_child he) (apart.below (nodes_below he))
    have support : outsideRows c m fb k a p (namedStore c c.page (n+1) nodeX) := by
      intro elem hit
      obtain ⟨e,he,rfl⟩ := identify_child (c:=c) layer.2.2.2 hit
      have lower := ih (old.child he) (old.stored_child he) (apart.child design old.clean.unique he layer.1)
      exact lower.bound.more (below_pane _ _ _ _ _ _)
    have sub : Preserves (mask k (images c m)) (mask h (images c m)) := hide (mask_keep h A) _
    have current : PageView (mask k (images c m)) fb c.tag p a (namedStore c c.page (n+1) nodeX) := by
      apply view_.1.move (design.pointer layer.1) _ sub
      · intro e he
        exact Carry.to_slot ((support e he).mono (NavigationSpliceRepack.projected (smaller a p k _)))
      · intro i hi
        have free := Finset.disjoint_right.mp (apart.entry layer.1) hi
        simp only [k,mask_lookup,ite_eq_right free]
    have payload : Preserves source k := design.source_ apart.covered
      (fun _ _ rd => a.subset p h _ _ (layer.2.2.1.source_ _ _ rd))
    have data := layer.2.2.1.under (mask_keep h A) held payload support
    refine ⟨?_,?_,current.bounds⟩
    · rw [Layer]
      exact ⟨layer.1,layer.2.1,data,SymbolicPath.well_map layer.2.2.2
        (fun _ _ mem => (projected_ _ mem).layer)⟩
    · obtain ⟨side,dir⟩ := current.directoryAt data.young
      rw [held.physical.header] at dir
      obtain ⟨live,v,rd,back⟩ := old.links _ List.mem_cons_self
      have free : p∉A := Finset.disjoint_right.mp (apart.entry layer.1)
        (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self))
      have notImage : p∉images c m := fun bad => (images_off joint bad (joint.allocated _ live)).1 rfl
      refine ⟨.ptr side,?_⟩
      rw [Display]
      exact ⟨⟨live,v,(lookup_mask _ notImage).trans ((lookup_mask _ free).trans rd),back⟩,
        ⟨side,rfl,dir⟩,fun _ he => (projected_ _ he).display⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
