module

public import DCH.Hull.ChartBucketRisePatchCascadePublishSide
import Mathlib.Tactic

/-! Terminal views survive the publication sweep. Their two endpoint keys remain readable under the final frozen mask. -/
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

theorem view_keep
    (steps : Admissions epoch page c m h requested post b k) (frame : Rows 6) :
    Kept (Arena.project (mask (mask h frame.keys) (images c m)))
      (Arena.project (mask (mask k frame.keys) (images post b))) := by
  rw [steps.images_,mask_union,mask_union]
  exact steps.project _

theorem leaf_extent
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (done : Filed c post P m b b' epoch fb x height nodeX v dst frame source u.heap page hasRoot)
    (seat : Seat post (mask (mask v.heap frame.keys) (images post b)) fb y j) :
    let heap := mask dst.heap frame.keys
    Enrol.Extent P.tag heap (frozen P b' heap) fb (b' (P.page y.1)).header (Sentinels.Symbolic.self 0 y) := by
  have base := done.staged.desk
  obtain ⟨motion,_,_⟩ := installed base.valid base.public_ done.staged.frame_
  have desk := base.track motion
  have member := desk.valid.joint.allocated _ seat.live
  obtain ⟨r,read,nil_,_⟩ := seat.page
  have same := desk.terminal _ member r (mask_keep _ _ _ _ read) nil_
  have site := leaf_site start_.stage.old seat desk.valid.joint desk.public_
    (by rw [sideWord,sideWord,same])
  let pre := mask v.heap frame.keys
  let heap := mask dst.heap frame.keys
  have addr := done.registry.previous _ seat.live
  obtain ⟨slot_,header_⟩ := prior_slot done.registry member
  have moved : Kept (Arena.project (frozen post b pre)) (Arena.project (mask heap (images P b'))) :=
    fun _ _ rd => view_keep done.registry frame _ _
      (NavigationSpliceRepack.projected (mask_subset (images_inside post b) pre) _ _ rd)
  have shield := (Flat.closed done.stored.joint done.public_).shield
  have hold {z} {l} (bound : SideAt fb post.tag (frozen post b pre) l z) :
      SideAt fb post.tag (frozen P b' heap) l z := by
    refine ⟨?_,bound.2⟩
    have key := shield.cut (bound.1.mono moved)
    rw [←mask_project,mask_twice (images_inside _ _)] at key
    exact key
  obtain ⟨p,s,z,l,d,hd_,ptr,rd,lo,hi,low,high⟩ := site
  have live : s∈(frozen post b pre).keys := Finmap.mem_of_lookup_eq_some rd
  rw [frozen,mask_keys,mask_keys] at live
  obtain ⟨live_,off⟩ := Finset.mem_sdiff.mp live
  have pass : Preserves (frozen post b pre) v.heap :=
    fun _ _ rd => mask_keep _ _ _ _ (mask_keep _ _ _ _ rd)
  obtain ⟨fresh_,visible_⟩ := side_external done.registry off (pass _ _ rd) lo (low.mono pass)
  have keep : ∀j∈v.heap.keys,j∉frame.keys → ∀r,v.heap.lookup j=some r →
      dst.heap.lookup j=some r → heap.lookup j=some r :=
    fun j _ hj _ _ hit => (lookup_mask _ hj).trans hit
  have cap : (b (post.page y.1)).header∈pre.keys := Finmap.mem_of_lookup_eq_some hd_
  rw [mask_keys] at cap
  have here := mask_keep _ _ _ _ hd_
  rw [done.registry.same_tag,addr,slot_]
  refine ⟨p,s,z,l,d,?_,ptr,?_,lo,hi,hold low,hold high⟩
  · exact keep _ (Finset.mem_sdiff.mp cap).1 (Finset.mem_sdiff.mp cap).2 _ here (header_.trans here)
  · rw [frozen,lookup_mask _ fresh_]
    exact keep _ (Finset.mem_sdiff.mp live_).1 (Finset.mem_sdiff.mp live_).2 _ (pass _ _ rd) visible_

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
