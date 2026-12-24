module

public import DCH.Hull.ChartBucketRisePatchFitRun
import Mathlib.Tactic

/-! The physical one-child repair writes new endpoint words but keeps the descriptor's terminal pointer at every level. -/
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

def Sealed (ids : Finset ℕ) (layout_ : ℕ→Layout) (marks : ℕ→ℕ) (h : Rows 6) :=
  ∀i∈ids,marker h (layout_ i).descriptor=some (.ptr (marks i))

theorem on_descriptor (i : ℕ) :
    (layout_ i).descriptor∈zone c layout_ marks i :=
  Finset.mem_insert_of_mem (List.mem_toFinset.mpr (by simp [Layout.mask]))

theorem Sealed.pass
    (sealed_ : Sealed ids layout_ marks h) (keep : Preserves (mask h A) k)
    (free : ∀i∈ids,(layout_ i).descriptor∉A) : Sealed ids layout_ marks k := by
  intro i hi
  have mark := sealed_ i hi
  rw [Shield.marker] at mark ⊢
  obtain ⟨_,rd,eq⟩ := Option.map_eq_some_iff.mp mark
  rw [keep _ _ ((lookup_mask _ (free _ hi)).trans rd)]
  exact congrArg some eq

theorem Backed.seal
    (panel : Backed c m fb h x height parent (layout_ parent.1) f_ pin_ A src_ changed_ remaining above barrier)
    (start_ : Forward c fb h c.page x first parent.1 height (Carry.child c x (height+1) parent) child_
      changed_ (remaining∪excluded c m barrier) trash (Carry.frame c x (height+1) parent::stack) u)
    (done : PublishedOne c c m fb u v trash stack c.page x height parent (layout_ parent.1) f_ pin_ A
      (Carry.slot (region (clean u.heap trash) (remaining∪excluded c m barrier)))
      (region (clean u.heap trash) (remaining∪excluded c m barrier)) (key c c.page (height+1) child_))
    (design : Zoning c m own source ids layout_ marks)
    (mem : parent.1∈ids)
    (sealed_ : Sealed ids layout_ marks (clean u.heap trash)) :
    Sealed ids layout_ marks (clean v.heap trash) := by
  have initial := sealed_ _ mem
  have previous := panel.current.houses
  have off_ := panel.current.protect (layout_ parent.1).descriptor (by simp [Layout.mask])
  rw [Shield.marker,start_.effect.outside _ off_] at initial
  have eq := Word.ptr.inj (Option.some.inj (previous.mark.symm.trans initial))
  have area := previous.covers panel.member
  rw [eq,panel.current.page_] at area
  intro i hi
  by_cases same : i=parent.1
  · subst i
    obtain ⟨_,_,_,held⟩ := done.output
    rw [←eq];exact held.mark
  have clear : (layout_ i).descriptor∉A∪f_.mutable := by
    intro hit
    apply Finset.disjoint_left.mp (design.split i hi parent.1 mem same) (on_descriptor i)
    apply area
    exact (Finset.mem_union.mp hit).elim (Finset.mem_union_right _)
      (fun found => Finset.mem_union_left _ (Finset.mem_union_left _ found))
  rw [Shield.marker,done.effect.outside _ clear]
  exact sealed_ i hi

theorem Stock.markers
    (stock : Stock c m fb h layout_ x first barrier n₀ origin j changed_ remaining stack height finalTree final_)
    (start_ : Forward c fb h c.page x first j n₀ origin updated changed_
      (remaining∪excluded c m barrier) trash stack u)
    (flag : u.reg 55=flagWord (u.reg 56))
    (design : Zoning c m own source ids layout_ marks)
    (old : Layer c m own source epoch fb ids layout_ height finalTree) :
    Layer c m own source epoch fb ids layout_ n₀ origin ∧
    ∃v time peak_,ascending.Runs u v time peak_ ∧
      (Sealed ids layout_ marks (clean u.heap trash) → Sealed ids layout_ marks (clean v.heap trash)) := by
  induction stock generalizing u with
  | root =>
    have done : testStack.target u=some false := by
      simp [testStack,Comparison.target,flag,start_.pending.end_,start_.pending.zero,flagWord]
    exact ⟨old,u,_,_,Routine.while_done (reg:=62) (body:=ascendBody) done,id⟩
  | @up n parent j W R N fs height t final_ f p A src_ panel rest ih =>
    have more : testStack.target u=some true := by
      simp [testStack,Comparison.target,flag,start_.pending.more,start_.pending.zero,flagWord]
    obtain ⟨v,call,next_,done⟩ := panel_runs j panel.current start_
    have go := Routine.seq_runs 62 call (markStack.sound 62 (markStack_exec next_.pending.zero)).1
    obtain ⟨layer,z,time,peak_,run,observe⟩ := ih next_.mark rfl old
    rw [Layer] at layer
    exact ⟨(retrace (powers c.tag) x layer.2.2.2 []).1,z,_,_,Routine.while_step more go run,
      fun sealed_ => observe (panel.seal (v:=v) start_ done design layer.1 sealed_)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
