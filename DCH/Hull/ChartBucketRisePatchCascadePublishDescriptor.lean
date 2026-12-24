module

public import DCH.Hull.ChartBucketRisePatchCascadePublishSignal
import Mathlib.Tactic

/-! No edit changes the descriptor address of a previously active directory. -/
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

variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ} {sl sr : Entries} {other_ desc hdr : ℕ} {ol nl or_ nr : List ℕ}
open Numeric (Duplex)

theorem descriptor_through
    (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
    (active : p∈c.pages)
    (private_ : Private c m p a)
    (head : a.header=(m p).header)
    (prior : Held (Arena.project h) p 3 (.ptr a.descriptor))
    (same : Held (Arena.project k) p 3 (.ptr a.descriptor))
    (keep : Preserves (a.kept p h) k) :
    Pointers c h k := by
  intro i live d held
  by_cases eq : c.page i=p
  · rw [eq] at held ⊢
    rw [Carry.field_unique held prior]
    exact same
  have mi := joint.allocated _ live
  have away : c.page i≠a.header := by
    rw [head]
    intro bad
    exact Finset.disjoint_left.mp (joint.fleet.apart _ mi _ active eq) (Finset.mem_insert_self ..)
      (Finset.mem_insert_of_mem (by rw [bad];exact Finset.mem_insert_self ..))
  have clear := private_ _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨_,mi,Finset.mem_insert_self ..⟩)) eq away
  obtain ⟨row,rd,desc⟩ := held
  refine ⟨_,NavigationSpliceRepack.projected keep _ _ ?_,desc⟩
  rw [Arena.project_lookup,a.outside _ _ clear,←Arena.project_lookup]
  exact rd

theorem step_descriptor
    (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
    (data : Data c m own source fb epoch.tree.fresh height parent a)
    (prep : Prepared c fb u (c.page parent.1) a (m (c.page parent.1)) A marker_ st site_ low high d de ls cell rs)
    (done : Step c fb u v (c.page parent.1) a (m (c.page parent.1)) A st site_ low high d de ls cell rs) :
    Pointers c u.heap v.heap := by
  refine descriptor_through joint (joint.allocated _ data.active) data.stored.private_
    data.stored.physical.header (descriptor prep.physical) ?_ done.kept
  rcases done.result with ⟨_,_,_,_,_,_,_,_,out,_⟩|⟨_,_,_,_,_,_,_,_,_,_,_,out,_⟩
  · have hd := descriptor out.physical
    exact hd
  have hd := descriptor (out.storage prep).1
  exact hd

theorem Pointers.cleaned
    (ptr : Pointers c own h) (clear : Disjoint own.keys A) :
    Pointers c own (mask h A) := by
  intro i active d held
  obtain ⟨v,rd,p⟩ := ptr _ active _ held
  obtain ⟨w,hit,_⟩ := held
  obtain ⟨_,actual,_⟩ := LeafPage.Numeric.physical hit
  have safe := Finset.disjoint_left.mp clear (Finmap.mem_of_lookup_eq_some actual)
  refine ⟨_,?_,p⟩
  rw [mask_project,lookup_mask _ safe]
  exact rd

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
