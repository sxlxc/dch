module

public import DCH.Hull.ChartBucketRisePatchCascadePublishSingleResult
import Mathlib.Tactic

/-! The existing-root branch and admission loop execute with the reconstructed layout. -/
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

variable {idx' : ℕ} {ext : Rows 6} {R : Finset ℕ}

variable {aux : Rows 6} {yT : Tier (height+1)}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem single_close
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra src r q)
    (eq : before.heap=own ∪ frame)
    (same : trash.toFinset=mid.heap.keys\(Insert.insert (fresh before.heap) before.heap.keys))
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (covered : Assigned ids height nodeX)
    (large : 256≤c.exponent) (logical : Packet.Current c epoch)
    (st_ : Origin c post m b own epoch)
    (desk : Desk post b epoch src.heap u.heap)
    (apart : Disjoint (trash.toFinset∪surround before frame) (post.area b))
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (anchor : AnchorLive u trash (fresh before.heap))
    (stock : Stock c m fb (clean u.heap trash) layout_ x epoch.tree.fresh (surround before frame)
      n₀ origin j changed_ remaining stack height nodeX final_)
    (queued : Pending post b source (visible u.heap trash (remaining∪excluded c m (surround before frame))) fb c.tag (u.reg 57)
      (growth c x epoch.tree.fresh j (n₀+1) origin).events)
    (guard_ : protect trash (remaining∪excluded c m (surround before frame))⊆(guardedArea c m own mid (footprintAt c layout_ marks x height nodeX ∅)))
    (arrive : Arriving c post m b own (mask mid.heap own.keys) source epoch fb ids layout_ marks (footprintAt c layout_ marks x height nodeX ∅) (guardedArea c m own mid (footprintAt c layout_ marks x height nodeX ∅)) x (surround before frame) trash
      n₀ origin j remaining u)
    (dis : own.Disjoint frame)
    (held : Preserves frame u.heap)
    (inside : changed_∪remaining⊆own.keys)
    (done_ : Resolved c fb x epoch.tree.fresh j n₀ origin (remaining∪excluded c m (surround before frame)) trash stack u) :
    ∃dst time peak,closeAndEnter.Runs u dst time peak ∧
      Installed c post m b epoch fb x height nodeX dst frame source src.heap := by
  have live := LivePages.of_archive old
  have outside := pages_outside old eq dis
  obtain ⟨v,_,run,_,page,ready⟩ := close_single tree_.ready eq same st_ desk held apart dis inside queued stock
    done_.1 anchor live outside (tree_.ready.limit _ tree_.ready.layers.active)
  obtain ⟨dst,P,b',entry,receipt⟩ := register_runs (hasRoot:=false) tree_.ready old st_ ready
  have call := Routine.seq_runs 62 (saveParent_runs u) (Routine.seq_runs 62 run entry)
  change existingRoot.Runs u dst _ _ at call
  have body := Routine.branch_runs (P:=withRoot) (Q:=existingRoot) done_.2.1 call
  refine ⟨dst,_,_,body,?_⟩
  have closed := done_.1
  obtain ⟨fresh_,⟨updated,one⟩,page,agree,log⟩ := closed
  have fwd : Forward c fb (clean u.heap trash) c.page x epoch.tree.fresh j n₀ origin updated changed_
      (remaining∪excluded c m (surround before frame)) trash stack (remember u) :=
    ⟨one.growth_,one.same,one.page_,⟨rfl,rfl,fun _ _ => rfl⟩,⟨one.pending.raw,one.pending.cleanup,one.pending.head,one.pending.zero⟩,one.ready⟩
  obtain ⟨t,y,time,go,charge,done,ptr,keep,_⟩ := stock.finish_runs fwd ⟨anchor.cursor,anchor.held⟩ live outside
  obtain rfl := PairPage.identical run go
  exact single_result start_ eq same tree_ covered large logical st_ desk apart old stable anchor
    stock queued guard_ arrive fwd run done.outcome done.log ptr keep receipt

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
