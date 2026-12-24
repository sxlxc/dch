module

public import DCH.Hull.ChartBucketRisePatchFitBranch
import Mathlib.Tactic

/-! Reconstruct the cutoffs on a child branch from only the local editable data and the staged hierarchy. -/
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

/-- A catalogue of internal labels. Leaf labels have no editable region. -/
def Member (ids : Finset ℕ) : (n : ℕ) → Tier (n+1) → Prop
  | 0,z => z.1∈ids
  | n+1,t => t.1∈ids ∧ ∀e∈t.2.dir.items,Member ids n e.data

theorem Member.top (m : Member ids n v₀) : v₀.1∈ids := by
  cases n with
  | zero => exact m
  | succ => exact m.1

theorem staged_child {e : Sentinels.Symbolic.Item (Tier (height+1))}
    (nd : (nodes (height+2) parent).Nodup) (mem : e∈parent.2.dir.items) :
    (nodes (height+1) e.data).Nodup := by
  rw [nodes] at nd
  obtain ⟨ls,rs,eq⟩ := List.append_of_mem mem
  rw [eq,List.flatMap_append,List.flatMap_cons] at nd
  exact (List.nodup_cons.mp nd).2.of_append_right.of_append_left

theorem isolate_root
    (cached : Cached g₀ (height+1) nodeX)
    (nd : (nodes (height+1) nodeX).Nodup)
    (member : Member ids height nodeX)
    (built : BuiltIn c m h source fb ids layout_ marks height nodeX)
    (design : Zoning c m h source ids layout_ marks)
    (apart : OffBranch c ids layout_ marks A height nodeX) :
    ReadyRoot c (mask (mask h A) (images c m)) fb height nodeX := by
  induction height generalizing A with
  | zero =>
    rw [BuiltIn] at built
    exact built.2.2.more (hide (mask_subset (apart.sub member.top) h) _)
  | succ n ih =>
    rw [Cached] at cached
    rw [BuiltIn] at built
    rw [Member] at member
    let p := c.page nodeX.1
    let a := layout_ nodeX.1
    let k := mask h A
    have support : outsideRows c m fb k a p (namedStore c c.page (n+1) nodeX) := by
      intro elem hit
      obtain ⟨e,he,rfl⟩ := identify_child (c:=c) cached.2 hit
      have lower := ih (well_item cached.2 he) (staged_child nd he) (member.2 _ he)
        (built.2 _ he) (apart.child design nd he member.1)
      exact lower.more (below_pane _ _ _ _ _ _)
    have sub : Preserves (mask k (images c m)) (mask h (images c m)) := hide (mask_keep h A) _
    have current : PageView (mask k (images c m)) fb c.tag p a (namedStore c c.page (n+1) nodeX) := by
      apply built.1.move (design.pointer member.1) _ sub
      · intro e he
        exact Carry.to_slot ((support e he).mono (NavigationSpliceRepack.projected (smaller a p k _)))
      · intro i hi
        have free := Finset.disjoint_right.mp (apart.entry member.1) hi
        simp only [k,mask_lookup,ite_eq_right free]
    exact current.bounds

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
