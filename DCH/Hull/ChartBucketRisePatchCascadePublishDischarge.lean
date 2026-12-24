module

public import DCH.Hull.ChartBucketRisePatchCascadePublishSingleClose
import Mathlib.Tactic

/-! Every actual execution on an overflowing input establishes the represented post-state. -/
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
theorem replay_close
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
    (held : Preserves frame u.heap)
    (anchor : AnchorLive u trash (fresh before.heap))
    (stable : Stream.Stable c own m epoch fb w)
    (dis : own.Disjoint frame)
    (halt : Terminal c post m b own (mask mid.heap own.keys) source epoch fb ids layout_ marks (footprintAt c layout_ marks x height nodeX ∅) (guardedArea c m own mid (footprintAt c layout_ marks x height nodeX ∅)) x (surround before frame) trash
      height nodeX u) :
    ∃dst time peak,closeAndEnter.Runs u dst time peak ∧
      Installed c post m b epoch fb x height nodeX dst frame source src.heap := by
  rcases halt with ⟨pair,live,queued,arrive⟩|⟨_,_,_,_,_,_,_,stock,done,queued,inside,_,guard_,arrive⟩
  · exact double_close start_ eq same tree_ covered large logical st_ desk apart old held anchor
      pair live queued arrive
  exact single_close start_ eq same tree_ covered large logical st_ desk apart old stable anchor
    stock queued guard_ arrive dis held inside done

/- The search, bottom split, event loop, root dispatch, drain and admission pass
of the costed program establish the complete layout on both possible return paths. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1300000 in
theorem split_layout : SplitLayout := by
  intro c post m b own frame source epoch fb ids layout_ marks height nodeX x i before mid afterW extra
    u dst r q w remaining large logical eq dis old stable tree_ covered keys _ input degree_ start_ _
    full run _
  have state := tree_.ready
  have plan := schedule tree_ old stable logical eq dis x
  have positive : 0<degree c.exponent := by unfold degree;positivity
  obtain ⟨_,_,_,top⟩ := start_.stack
  have clear := plan.apart.protected start_.writable old keys
  obtain ⟨_,prep,guard_⟩ := start_.guarded eq old keys input clear
  have paid := entries_le state.root_ start_.entered.lessOrGreater (order c x (height+1) nodeX)
  obtain ⟨v,l,k',p,d,call,made⟩ := cut_runs start_.stage prep guard_ top positive full start_.checked.cached paid
  have intact := guard_.safe.trans (Payload.kept made.fixed_.outside)
  obtain ⟨s,_,_,trash,go,same,anchor,st_,desk,held,apart,halt⟩ :=
    replay_start start_ eq old keys input stable logical tree_ covered positive made call dis degree_
      clear guard_.safe intact
  obtain ⟨out,_,_,last,ready⟩ := replay_close start_ eq same tree_ covered large logical st_ desk apart
    old held anchor stable dis halt
  obtain rfl := PairPage.identical run (Routine.seq_runs 62 call (Routine.seq_runs 62 go last))
  exact ready

end Publish

end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
