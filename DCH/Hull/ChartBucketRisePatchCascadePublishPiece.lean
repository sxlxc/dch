module

public import DCH.Hull.ChartBucketRisePatchCascadePublishPeer
import Mathlib.Tactic

/-! Compile a half of a bottom split on any local heap retaining its own zone and the child seats. -/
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

variable {peer mr idx : ℕ} {E : Finset ℕ} {side_ : Side}

theorem piece
    (tag : post.tag=c.tag) (sameTag : P.tag=post.tag)
    (addr : P.page idx=p)
    (prior : Preserves q (L.kept p h))
    (adjacent : Preserves q (R.kept peer h))
    (phys : Storage h peer slot R)
    (ptr : marker h R.descriptor=some (.ptr mr))
    (ne : p≠peer)
    (rows : List.Forall₂ (Located post (mask q A) fb L.slot) L.children es)
    (same : PageCollectMachine.items (store post (idx,side_)).dir=es)
    (nd : (L.children.map Cell.descriptor).Nodup) (len : es.length=side_.arity)
    (ordinary : L.ordinary.length≤1+12*es.length)
    (history : L.history.length≤4+6*NavigationTraversal.count (namedSide c side_).dir)
    (look : Screened (Locate.addr post 0) f fb post.tag h (A∪(cells R.children).toFinset)
      peer R.descriptor p (namedSide c side_))
    (flags_ : ∀y : Child,f (PairPage.item post y).data=L.slot y.1)
    (keep : Preserves (mask h (A∪envelope R peer mr)) (mask k E)) :
    Bottom post P k E fb (idx,side_) L := by
  let child : Parent := (idx,side_)
  have vals : store post child=namedSide c side_ := by
    change namedSide post side_=_
    simp only [namedSide,tag]
  have aligned_ : Aligned post (mask q A) fb child L := by
    rw [Aligned,same]
    exact rows
  have ready := aligned_peer phys ptr prior adjacent aligned_ keep
  have clear (e) (mem : e∈PageCollectMachine.items (store post child).dir) :
      Locate.addr post 0 e.data≠peer := by
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned aligned_ mem
    obtain ⟨_,rd,_⟩ := seat.page
    have inside := Payload.kept adjacent (Finmap.mem_of_lookup_eq_some (mask_keep _ _ _ _ rd))
    change post.page y.1≠peer
    exact fun eq => off inside (by rw [eq];exact List.mem_cons_self)
  have shown := screen_peer phys ptr ne clear (vals.symm ▸ look)
  refine ⟨by rw [len] at ordinary;exact ordinary,?_,rows.length_eq.trans len,nd,?_,f,?_,?_⟩
  · change L.history.length≤4+6*NavigationTraversal.count (namedSide P side_).dir
    simpa only [namedSide,sameTag,tag] using history
  · change Aligned post (masked L (P.page idx) k E) fb child L
    rw [addr];exact ready
  · change Screen _ _ _ _ _ (P.page idx) (store post child)
    rw [addr]
    exact shown.more (NavigationSpliceRepack.projected keep)
  · intro e mem
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned ready mem
    exact ⟨y,rfl,by rw [flags_];exact seat.mono (smaller _ _ _ _)⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
