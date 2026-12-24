module

public import DCH.Hull.ChartBucketRisePatchCascadePublishSplitMasks
import Mathlib.Tactic

/-! The two leaf-level returns of the real split are ready for the next parent, with the updated layout and the unaffected pages recorded together. -/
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

structure Forked (post P : Config) (b b' : Fleet) (h k frame source : Rows 6) (fb : Row)
    (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ)
    (i j : ℕ) (B : Finset ℕ) (n : ℕ) (l r : Tier (n+1))
    (layout' : ℕ→Layout) (marks' : ℕ→ℕ) : Prop where
  ledger : Ledger post P b b' k frame source (Insert.insert j ids) layout' marks'
  rewrite_ : Rewrite P h k ids (Insert.insert j ids) layout_ layout' marks marks'
    (zone P layout_ marks i) (ids.erase i)
  left : Scaffold post P b' (mask k B) fb (Insert.insert j ids) layout' marks' false n l
  right : Scaffold post P b' (mask k B) fb (Insert.insert j ids) layout' marks' false n r


variable (cut_ : Cleaved c post b epoch fb x z o a r u v A l k' j p d hd ord nav ord' nav')
include cut_

theorem Cleaved.forked {B : Finset ℕ}
    (old : Ledger post P b b' u.heap frame source ids layout_ marks)
    (supp : Hold post P b b' u.heap frame source)
    (occupied : post.area b⊆u.heap.keys)
    (entry : layout_ z.1=a) (mi : z.1∈ids) (mj : epoch.tree.fresh+2∉ids)
    (active : P.active (epoch.tree.fresh+2))
    (left : P.page z.1=c.page z.1) (slot_ : b' (c.page z.1)=b (c.page z.1))
    (right : P.page (epoch.tree.fresh+2)=p) (slot' : b' p=Enrol.start hd)
    (tag : post.tag=c.tag) (same : P.tag=post.tag)
    (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity)
    (pos : 0<degree c.exponent)
    (ext : outsideZones P layout_ marks ids z.1⊆A)
    (sub : B⊆A)
    (image : images P b'⊆A) :
    ∃layout' marks',Forked post P b b' u.heap v.heap frame source fb ids layout_ marks z.1
      (epoch.tree.fresh+2) B 0 (z.1,l) (epoch.tree.fresh+2,k') layout' marks' := by
  let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
  let R := second a r epoch j (degree c.exponent) d hd ord' nav'
  let n := epoch.tree.fresh+2
  obtain ⟨mr,lo,hi,book,step⟩ := cut_.allocate old supp occupied entry mi mj active left slot_ right slot'
  have ne : z.1≠n := fun eq => mj (show n∈ids from eq ▸ mi)
  obtain ⟨low,high⟩ := split_masks (L:=L) (R:=R) (mr:=mr) (layout_:=layout_) (marks:=marks) (P:=P) mi mj
  rw [right] at low
  rw [left] at high
  obtain ⟨lhs,rhs⟩ := cut_.siblings tag same left right lo hi cached full pos
    (between_masks low ext sub image) (between_masks high ext sub image)
  refine ⟨_,_,book,step,?_,?_⟩
  · rw [Scaffold]
    change Bottom _ _ _ _ _ _ (twoLayouts layout_ z.1 n L R z.1)
    rw [twoLayouts,Function.update_of_ne ne,Function.update_self]
    exact lhs
  · rw [Scaffold]
    change Bottom _ _ _ _ _ _ (twoLayouts layout_ z.1 n L R n)
    rw [twoLayouts,Function.update_self]
    exact rhs

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
