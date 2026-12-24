module

public import DCH.Hull.ChartBucketRisePatchCascadePublishCompactObserve
import Mathlib.Tactic

/-! The compact return is replayed up to the actual stack drain, with all storage ready for registration. -/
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
set_option maxHeartbeats 1100000 in
theorem compact_finish {time peak}
    (compat_ : Compat c P m b' own ids labels)
    (old : OwnedTree c m own source epoch fb ids layout_ marks height finalTree)
    (clear : Leeway c ids layout_ marks x A height finalTree)
    (stock : Stock c m fb (clean u.heap trash) layout_ x epoch.tree.fresh (surround before frame) n₀ origin j changed_ remaining stack height finalTree final_)
    (upper : ∀i∈ids,c.page i∈remaining → layouts i=layout_ i ∧ numbers i=marks i)
    (ledger_ : Ledger post P b b' (clean u.heap trash) ext source labels layouts numbers)
    (supp : Hold post P b b' (clean u.heap trash) ext source)
    (start_ : Forward c fb (clean u.heap trash) c.page x epoch.tree.fresh j n₀ origin updated changed_
      (remaining∪excluded c m (surround before frame)) trash stack u)
    (guard_ : ext.keys=surround before frame)
    (free : Disjoint ext.keys (images post b))
    (anchor : AnchorLive u trash (fresh before.heap))
    (call : finish.Runs u dst time peak)
    (outcome : (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) finalTree).result=.one yT) :
    Ledger post P b b' dst.heap frame source labels layouts numbers ∧
      (Pointers c own (mask dst.heap frame.keys) → Preserves source (mask dst.heap frame.keys) →
        Peers c post P m b' own source epoch fb ids layout_ marks A (mask dst.heap frame.keys) labels layouts numbers →
        Shape post P b' (mask dst.heap frame.keys) fb labels layouts numbers n₀ updated →
        Shape post P b' (mask dst.heap frame.keys) fb labels layouts numbers height yT) := by
  obtain ⟨v,new_,_,_,ascent,out,supp',ledger',observe⟩ := compact_observe (u:=marked u)
    compat_ old clear stock upper ledger_ supp start_.mark rfl
  have run := Routine.seq_runs 62 (markStack.sound 62 (markStack_exec start_.pending.zero)).1 ascent
  have alive : AnchorLive v trash (fresh before.heap) := by
    refine ⟨?_,?_⟩
    · have plain := start_.shrink (B:=remaining) Finset.subset_union_left
      obtain ⟨t,_,_,run',_,_,_,_,saved⟩ := climb_runs stock.levels plain
      obtain rfl := PairPage.identical (show climb.Runs u v _ _ from run) run'
      exact (saved 59 (by decide)).trans anchor.cursor
    · rw [out.effect.shape];exact anchor.held
  obtain ⟨end_,sweep,tidy⟩ := drain_runs out.pending alive
  obtain rfl := PairPage.identical call (Routine.seq_runs 62 run sweep)
  obtain rfl := BTree.Growth.one.inj (out.growth_.symm.trans outcome)
  have pass := tidy.surround before frame
  refine ⟨ledger'.masked supp' ?_ ?_ free,(observe _ pass).2⟩
  · rw [guard_]
    exact fun _ _ rd => mask_keep _ _ _ _ (pass _ _ rd)
  · rw [guard_]
    exact Finset.subset_insert ..

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
