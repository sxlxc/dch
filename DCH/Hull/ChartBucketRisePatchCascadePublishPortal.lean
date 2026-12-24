module

public import DCH.Hull.ChartBucketRisePatchCascadePublishLocal
import Mathlib.Tactic

/-! A directory read remains valid under extensions of the four fields visible to the routing program. -/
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

structure Portal (P : Config) (h : Rows 6) (fb : Row) (n : ℕ) (t : Tier (n+1)) (hd : ℕ) : Prop where
  read : Held (Arena.project h) (P.page t.1) 1 (.ptr hd)
  dir : ∀{k : Rows 6},Kept (Arena.project h) (Arena.project k) → Well n (fun _ => True) t.2.dir →
    ∃side,DirectoryAt P k fb n t hd side

theorem reader (current : Room h fb c.tag (c.page v₀.1) a (namedStore c c.page n v₀)) :
    Held (Arena.project h) (c.page v₀.1) 1 (.ptr a.header) := by
  obtain ⟨f,_,_,pg,_,house,_⟩ := current
  obtain ⟨_,read⟩ := house.face.page
  rw [pg] at read
  rw [house.header]
  exact ⟨_,read,rfl⟩

theorem view_more (current : PageView h fb c.tag (c.page v₀.1) a (namedStore c c.page n v₀))
    (keep : Kept (Arena.project h) (Arena.project k)) :
    PageView k fb c.tag (c.page v₀.1) a (namedStore c c.page n v₀) :=
  ⟨current.room.mono keep,current.directory.imp (fun old => old.more keep)
    (fun old => old.move (.more keep))⟩

theorem from_view (current : PageView h fb c.tag (c.page v₀.1) a (namedStore c c.page n v₀)) :
    Portal c h fb n v₀ a.header :=
  ⟨reader current.room,fun keep good => (view_more current keep).directoryAt good⟩

theorem from_room
    (current : Room h fb c.tag (c.page v₀.1) a (namedStore c c.page n v₀))
    (root_ : ∃root,Held (Arena.project h) (c.page v₀.1) 0 (.ptr root) ∧
      Shield.Ordinary id (Arena.project h) (namedStore c c.page n v₀) root) :
    Portal c h fb n v₀ a.header := by
  refine ⟨reader current,?_⟩
  intro k keep valid
  have lifted := current.mono keep
  obtain ⟨f,pin,A,pg,arity,house,_,_,lay⟩ := lifted
  obtain ⟨root_,ptr,path⟩ := root_
  obtain ⟨r,row,first_⟩ := ptr.mono keep
  have numeric := BTree.Addressed.DirectoryMachine.Stored.mono keep path
  have canon := canonical_tree valid c
  unfold namedStore at lay numeric
  simp only [Sentinels.Symbolic.RecordKeys.Store.named] at lay numeric
  rw [←mapped_tree c n v₀.2.dir] at lay numeric
  have typed := Patch.Foot.relabel canon lay
  have binding := typed.binding (fun _ _ rd => rd)
  obtain ⟨_,read⟩ := house.face.page
  rw [pg] at read
  obtain ⟨v,rd,eq⟩ := LeafPage.Numeric.physical row
  have slot_ : physicalSlots c k (n+1) (tree c (n+1) v₀)=f.low := by
    apply Carry.low_eq
    change Carry.Low _ (c.page v₀.1) _
    exact ⟨f.header,f.side,⟨_,read,rfl⟩,house.face.header,⟨_,house.face.side,rfl⟩⟩
  refine ⟨f.side,⟨v,root_,rd,(congrFun eq 0).trans first_,Numeric.relabel numeric⟩,
    ⟨f.high,?_⟩,by rw [house.header];exact house.face.header⟩
  have view_ := house.face.sidecar binding
  rw [arity] at view_
  rw [slot_]
  exact view_

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
