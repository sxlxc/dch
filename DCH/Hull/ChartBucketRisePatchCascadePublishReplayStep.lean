module

public import DCH.Hull.ChartBucketRisePatchCascadePublishInterpreted
public import DCH.Hull.ChartBucketRisePatchCascadePublishDescriptor
import Mathlib.Tactic

/-! One real execution of the ancestor program supplies its sibling log and advances the page layout. -/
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1400000 in
theorem replay_step {time peak}
    (joint : Joint c.registry c.extra c.pages c.page c.point own epoch.db.links m)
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
    (desc : Held (Arena.project own) (c.page (Carry.child c x (height+1) parent).1) 3 (.ptr d))
    (keep : Preserves (mask own changed_) (clean u.heap trash))
    (early : parent.1<epoch.tree.fresh) (higher : j≤epoch.tree.fresh) (positive : 0<degree c.exponent)
    (live : (protect trash (remaining∪excluded c m barrier))⊆u.heap.keys)
    (addr : u.reg 1=.ptr d)
    (start_ : Waiting c fb x epoch.tree.fresh parent.1 height (Carry.child c x (height+1) parent)
      (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u)
    (call : step.Runs u dst time peak)
    (last : Signal page requested c (visible dst.heap trash (above∪excluded c m barrier)) fb
      (dst.reg 57) (growth c x epoch.tree.fresh j (height+2) parent).events h) :
    Signal page requested c (visible u.heap trash (remaining∪excluded c m barrier)) fb
      (u.reg 57) (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).events h ∧
      Pointers c u.heap dst.heap ∧
      ∀{labels layout' marks'},March c post P m b b' own frame source epoch fb ids layout_ marks A B u.heap labels layout' marks'
      remaining (protect trash (remaining∪excluded c m barrier)) height (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)) →
      ∃labels' layouts numbers,March c post P m b b' own frame source epoch fb ids layout_ marks A B dst.heap labels' layouts numbers
      above (protect trash (above∪excluded c m barrier)) (height+1) (growth c x epoch.tree.fresh j (height+2) parent) := by
  obtain ⟨fresh_,left,right,pg,ld,rd,offer,pins,log⟩ := start_
  obtain rfl := Word.ptr.inj (addr.symm.trans offer.first_)
  obtain ⟨s,ls,cell,rs,run,eq,pending,same,ok⟩ := prepare data desc panel keep offer pins
  have inside : ((layout_ parent.1).mask (c.page parent.1)).toFinset⊆remaining∪excluded c m barrier := by
    rw [←panel.current.page_]
    exact fun _ hit => Finset.mem_union_left _ (panel.covers (Finset.mem_insert_of_mem hit))
  have degree_ := (same 58 (by decide)).trans pins.degree_
  have less := panel.current.future
  have alive : protect trash (above∪excluded c m barrier)⊆s.heap.keys := by
    rw [eq]
    exact (Finset.union_subset_union (Finset.Subset.refl _) less).trans live
  have raw : Raw pg c.tag (visible s.heap trash (remaining∪excluded c m barrier)) fb (s.reg 57)
      (.ptr (pg parent.1))
      (growth c x epoch.tree.fresh parent.1 (height+1) (Carry.child c x (height+1) parent)).events := by
    rw [same 57 (by decide),eq]
    exact log
  obtain ⟨t,go,_⟩ :=
    repair_runs data offer.agree offer.growth_ early higher positive fresh_ ok alive pending degree_ inside less raw
  have dst_ := PairPage.identical call (Routine.seq_runs 62 run go)
  subst t
  obtain ⟨v,done,printed,branch⟩ := parent_output data desc panel keep offer pins eq ok alive positive
  obtain ⟨back,append,later,supplied⟩ := signal data offer.agree offer.growth_ early higher fresh_ ok alive
    pending degree_ inside less raw done branch go last
  rw [same 57 (by decide),eq] at back
  have step_ := step_descriptor joint data ok done
  rw [eq] at step_
  refine ⟨back,fun i hi d held => (step_ i hi d held).mono (NavigationSpliceRepack.projected append),?_⟩
  intro labels layout' marks' active
  have site := interpreted st_ desk data panel prior old clear footprint_ guard_ add active back log
    offer.agree offer.growth_
  rw [←eq] at site
  have held := done.kept
  rw [eq] at held
  have wires := parent_links data desc panel keep offer pins ok.children ok.first_ held
  obtain ⟨labels',layouts,numbers,next_⟩ := site.outcome (j:=j) ok alive (done.raw inside less)
    wires done printed (fun i hi => st_.limit _ (prior _ hi)) fresh_ positive add later supplied
  exact ⟨_,_,_,next_.more append (Finset.Subset.refl _)⟩

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
