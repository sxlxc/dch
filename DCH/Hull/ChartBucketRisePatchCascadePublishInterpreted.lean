module

public import DCH.Hull.ChartBucketRisePatchCascadePublishSignal
import Mathlib.Tactic

/-! Decode the stored parent position and the two returned addresses on the pre-admission heap. -/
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

theorem interpreted
    (st_ : Origin c post m b own epoch)
    (desk : Desk post b epoch after u.heap)
    (data : Data c m own source fb epoch.tree.fresh height parent (layout_ parent.1))
    (panel : Backed c m fb own x height parent (layout_ parent.1) f_ pin_ cut src_ changed_ remaining above barrier)
    (prior : ∀i∈ids,c.active i)
    (old : OwnedTree c m own source epoch fb ids layout_ marks (height+1) parent)
    (clear : Leeway c ids layout_ marks x A (height+1) parent)
    (footprint_ : remaining⊆A)
    (guard_ : (protect trash (remaining∪excluded c m barrier))⊆B)
    (add : Admissions epoch page post b h requested P b' k)
    (active : March c post P m b b' own frame source epoch fb ids layout_ marks A B u.heap labels layout' marks'
      remaining (protect trash (remaining∪excluded c m barrier)) height (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)))
    (back : Signal page requested c (visible u.heap trash (remaining∪excluded c m barrier)) fb
      (u.reg 57) (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).events h)
    (raw : Raw pg c.tag (visible u.heap trash (remaining∪excluded c m barrier)) fb (u.reg 57) (.ptr (pg parent.1))
      (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).events)
    (agree : Agree c epoch.tree.fresh pg)
    (tagged : (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).result=.two lhs rhs) :
    AtParent c post P m b b' own frame source epoch fb ids layout_ marks A B u.heap labels
      layout' marks' remaining above (protect trash (remaining∪excluded c m barrier)) (protect trash (above∪excluded c m barrier)) height parent x pg lhs rhs := by
  have inside : ((layout_ parent.1).mask (c.page parent.1)).toFinset⊆remaining := by
    rw [←panel.current.page_]
    exact fun _ hit => panel.covers (Finset.mem_insert_of_mem hit)
  have less : (protect trash (above∪excluded c m barrier))⊆(protect trash (remaining∪excluded c m barrier)) :=
    Finset.union_subset_union (Finset.Subset.refl _) panel.current.future
  have site := parent_site data panel st_ desk
  have blocked : c.page parent.1∈remaining := inside (List.mem_toFinset.mpr List.mem_cons_self)
  refine ⟨active,old,st_.limit,clear,panel.prior,?_,blocked,footprint_ blocked,less.trans guard_,?_,?_,
    desk.valid.joint.live,?_,(named_slot add site.member).2.trans site.same.symm,add.same_tag.trans st_.growth_.tag,
    tagged,active.roster.address st_ prior back.back add raw agree⟩
  · rw [←panel.current.page_]
    exact fun hit => Finset.disjoint_left.mp panel.clear
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr List.mem_cons_self)) (Finset.mem_union_left _ hit)
  · exact inside.trans (Finset.subset_union_left.trans (Finset.subset_union_right.trans guard_))
  · rw [add.images_]
    exact st_.image.trans (Finset.subset_union_left.trans
      (Finset.subset_union_right.trans Finset.subset_union_right))
  · intro i hit
    exact (add.previous _ ((st_.growth_.active _).mpr (Or.inr hit))).trans (st_.growth_.address i hit)

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
