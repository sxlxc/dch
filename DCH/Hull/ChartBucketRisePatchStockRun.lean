module

public import DCH.Hull.ChartBucketRisePatchStockReset
import Mathlib.Tactic

/-! Execute the same costed fit program with restored parent data in the returned heap. -/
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

theorem recover_mask
    (later : Preserves (mask (clean v.heap trash) (remaining∪barrier)) k)
    (sub : trash.toFinset∪barrier⊆A) :
    Preserves (mask v.heap (remaining∪A)) k := by
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  apply later
  have outside : i∉trash.toFinset∪barrier := fun hit => off (Finset.mem_union_right _ (sub hit))
  simp only [Finset.mem_union,not_or] at outside off
  rw [lookup_mask _ (by simp [off.1,outside.2]),clean,lookup_mask _ outside.1]
  exact rd

theorem fit_return_runs
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (plan : Plan c m own source epoch fb height nodeX ids layout_ x remaining (surround before frame))
    (room : (bottom c x height nodeX).2.arity<2*degree c.exponent) :
    ∃dst y,ascend.Runs u dst (ascentTime c epoch x) (u.size+Rise.cap c epoch x) ∧
      FitReturn c post m b own frame source epoch fb height nodeX y layout_ x before mid r u dst remaining := by
  let z := bottom c x height nodeX
  obtain ⟨_,_,_,top⟩ := start_.stack
  have clear := plan.agenda.apart.protected start_.writable old keys
  obtain ⟨_,prep,guard_⟩ := start_.guarded eq old keys input clear
  have paid := entries_le state.root_ start_.entered.lessOrGreater (order c x (height+1) nodeX)
  obtain ⟨v,l,call,small_⟩ := small_runs start_.stage prep guard_ top room start_.checked.cached paid
  have made : BottomEdit c post b own epoch fb height nodeX layout_ x mid r u v (remaining∪images c m) l :=
    small_
  obtain ⟨j,stack,trash,path_,anchor,count,keep,fwd⟩ := start_.protected_forward state eq degree_ made
  obtain ⟨final_,stock⟩ := plan.parents j stack path_
  obtain ⟨dst,y,time,go,charge,ready,ptr_,later,restore⟩ :=
    (stock.promote keep).finish_runs fwd anchor (LivePages.of_archive old) (pages_outside old eq dis)
  have ascended : Ascended c post m b own epoch fb height nodeX y layout_ x before mid r u dst remaining :=
    ⟨ready.outcome,ready.root_,ready.page_,ready.log.trans
      ((small_.saved 57 (by decide)).trans start_.returned.log),v,l,stack,trash,final_,
      made.restrict Finset.subset_union_left,fwd.pending,keep,count,ready⟩
  have reclaim := ascended.reclaim start_ state eq dis degree_ plan.agenda.apart
  have stable := (start_.pointer state eq degree_ made fwd.pending old keep).follow ptr_
  have result := (restore.restore state.layers stable reclaim.keys).2
  obtain ⟨_,same,_⟩ := Fixed.anchor start_ state eq degree_ made.fixed fwd.pending
  have protected_ := recover_mask later (start_.barriers state eq degree_ made fwd.pending)
  have total := growth_time (x:=x) state
  have length := count.le.trans (count_le (c:=c) x state.root_)
  have combined := Routine.seq_runs 62 call go
  refine ⟨dst,y,combined.mono ?_ (max_le le_rfl call.output_size),ascended,reclaim,stable,
    v,l,trash,stack,call,fwd.pending,same,made,later,protected_,result⟩
  unfold ascentTime;omega

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
