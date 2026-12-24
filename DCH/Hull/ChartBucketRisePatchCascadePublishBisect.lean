module

public import DCH.Hull.ChartBucketRisePatchCascadePublishAllocation
import Mathlib.Tactic

/-! Convert the physical side effects of any split into one precise update of the page catalogue. -/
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

theorem Ledger.bisect {mr : ℕ}
    (old : Ledger post P b b' h frame source ids layout_ marks)
    (supp : Hold post P b b' h frame source)
    (occupied : post.area b⊆h.keys)
    (mi : i∈ids) (mj : j∉ids) (active : P.active j)
    (left : Storage k (P.page i) (b' (P.page i)) L)
    (right : Storage k (P.page j) (b' (P.page j)) R)
    (lk : Preserves ((layout_ i).kept (P.page i) h) (L.kept (P.page i) k))
    (rk : Preserves ((layout_ i).kept (P.page i) h) (R.kept (P.page j) k))
    (lo : marker k L.descriptor=some (.ptr (marks i)))
    (hi : marker k R.descriptor=some (.ptr mr))
    (fresh : mr∉((layout_ i).kept (P.page i) h).keys)
    (clear : Disjoint (envelope L (P.page i) (marks i)) (envelope R (P.page j) mr)) :
    let layout' := twoLayouts layout_ i j L R
    let marks' := Function.update marks j mr
    Ledger post P b b' k frame source (Insert.insert j ids) layout' marks' ∧
    Rewrite P h k ids (Insert.insert j ids) layout_ layout' marks marks'
      (zone P layout_ marks i) (ids.erase i) :=
  old.divide supp mi mj (fun _ _ rd => L.subset _ _ _ _ (lk _ _ rd))
    (old.repaint mi occupied lk lo left)
    (old.new_page mi occupied left rk hi active right fresh clear) clear


variable (cut_ : Cleaved c post b epoch fb x z o a r u v A l k' j p d hd ord nav ord' nav')
include cut_

theorem Cleaved.allocate
    (old : Ledger post P b b' u.heap frame source ids layout_ marks)
    (supp : Hold post P b b' u.heap frame source)
    (occupied : post.area b⊆u.heap.keys)
    (entry : layout_ z.1=a) (mi : z.1∈ids) (mj : epoch.tree.fresh+2∉ids)
    (active : P.active (epoch.tree.fresh+2))
    (left : P.page z.1=c.page z.1) (slot_ : b' (c.page z.1)=b (c.page z.1))
    (right : P.page (epoch.tree.fresh+2)=p) (slot' : b' p=Enrol.start hd) :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    let n := epoch.tree.fresh+2
    let layout' := twoLayouts layout_ z.1 n L R
    ∃mr,marker v.heap a.descriptor=some (.ptr (marks z.1)) ∧ marker v.heap d=some (.ptr mr) ∧
      Ledger post P b b' v.heap frame source (Insert.insert n ids) layout' (Function.update marks n mr) ∧
      Rewrite P u.heap v.heap ids (Insert.insert n ids) layout_ layout' marks (Function.update marks n mr)
        (zone P layout_ marks z.1) (ids.erase z.1) := by
  obtain ⟨ml,mr,prev,lo,hi,fresh,dis⟩ := cut_.markers
  have prior := old.marker_ _ mi
  rw [entry] at prior
  obtain rfl := Word.ptr.inj (Option.some.inj (prev.symm.trans prior))
  refine ⟨mr,lo,hi,old.bisect supp occupied mi mj active ?_ ?_ ?_ ?_ lo hi ?_ ?_⟩
  · rw [left,slot_]; exact cut_.storage.1
  · rw [right,slot']; exact cut_.storage.2
  · rw [entry,left]; exact cut_.parts.2.1
  · rw [entry,left,right]; exact cut_.parts.2.2
  · rw [entry,left];exact fresh
  · rw [left,right];exact dis

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
