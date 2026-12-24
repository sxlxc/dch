module

public import DCH.Hull.ChartBucketRisePatchFitMarkers
import Mathlib.Tactic

/-! Recover the physical terminal pointers after the actual compiled ascent and path deallocation. -/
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

variable {r' : Splice} {B : Finset ℕ}

open Sentinels.Symbolic (nodes powers)
open SymbolicPath (Snapshot)
variable {tX : Tier n} {yT : Tier (height+1)}

variable {marks : ℕ→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ} {tag : Point→ℕ}
open NavigationSpliceRepack (hide)
open PageResidentMachine (item)

theorem marker_move
    (old : marker h d=some (.ptr i)) (keep : Preserves h k) :
    marker k d=some (.ptr i) := by
  rw [marker] at old ⊢
  obtain ⟨_,rd,eq⟩ := Option.map_eq_some_iff.mp old
  rw [keep _ _ rd];exact congrArg some eq

theorem FitReturn.sealed {time cap : ℕ}
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (run : ascend.Runs u dst time cap)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (plan : Plan c m own source epoch fb height nodeX ids layout_ x remaining (surround before frame))
    (design : Zoning c m own source ids layout_ marks) :
    Sealed ids layout_ marks (mask dst.heap frame.keys) := by
  let z := bottom c x height nodeX
  obtain ⟨v,l,_,_,call,_,_,edit,_⟩ := made.restored
  obtain ⟨j,stack,trash,path_,anchor,count,keep,fwd⟩ := start_.protected_forward state eq degree_ edit
  obtain ⟨final_,stock⟩ := plan.parents j stack path_
  have plain := fwd.shrink (B:=remaining) Finset.subset_union_left
  obtain ⟨v',_,_,go,_,out,_,_,saved⟩ := climb_runs (stock.promote keep).levels plain
  have alive : AnchorLive v' trash (fresh before.heap) := by
    refine ⟨(saved 59 (by decide)).trans anchor.cursor,?_⟩
    rw [out.effect.shape,←plain.effect.shape];exact anchor.held
  obtain ⟨dst',sweep,tidy⟩ := drain_runs out.pending alive
  obtain ⟨layer,t,_,_,ascent,observe⟩ := (stock.promote keep).markers fwd.mark rfl design state.layers
  have init := Routine.seq_runs 62 (markStack.sound 62 (markStack_exec fwd.pending.zero)).1 ascent
  obtain rfl := PairPage.identical go (show climb.Runs v t _ _ from init)
  obtain rfl := PairPage.identical run (Routine.seq_runs 62 call (Routine.seq_runs 62 go sweep))
  have freeSource := surround_free eq dis
  apply Sealed.pass (observe _) (tidy.surround before frame)
  · exact fun i hi => Finset.disjoint_left.mp freeSource (design.live ((one_zone hi) (on_descriptor i)))
  rw [Layer] at layer
  intro i hi
  by_cases equal : i=z.1
  · subst i
    have prior_ := marker_move (design.mark _ hi) (start_.pass eq).2
    obtain ⟨_,_,_,_,_,_,_,one_⟩ := edit.made
    have at_ := one_.mark.trans prior_
    have clear := start_.barriers state eq degree_ edit fwd.pending
    have known := design.live ((one_zone hi) (on_descriptor z.1))
    have notTrash : (layout_ z.1).descriptor∉trash.toFinset := by
      intro hit
      have outside := clear (Finset.mem_union_left _ hit)
      rw [mask_keys] at outside
      exact (Finset.mem_sdiff.mp outside).2 known
    rw [Shield.marker,clean,lookup_mask _ notTrash]
    exact at_
  · have away : (layout_ i).descriptor∉bottomRange c layout_ z := fun hit =>
      Finset.disjoint_left.mp (design.split _ hi _ layer.1 equal) (on_descriptor i)
        (Finset.mem_insert_of_mem hit)
    apply marker_move _ keep
    rw [Shield.marker,lookup_mask _ away]
    exact design.mark _ hi

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
