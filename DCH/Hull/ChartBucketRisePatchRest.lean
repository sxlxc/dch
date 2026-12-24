module

public import DCH.Hull.ChartBucketRisePatchBegin
import Mathlib.Tactic

/-! Connect the physical lower edit and every singleton ancestor return. The static agenda and protected operands concern only the original store. -/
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

structure Agenda (c : Config) (m : Fleet) (own source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout)
    (x : Leaf) (remaining : Finset ℕ) : Prop where
  apart : let z := bottom c x height t
    Separate c own source fb z (layout_ z.1) remaining
  parents : let z := bottom c x height t
    ∀j stack,Path c m own source epoch fb ids layout_ x 0 z j stack height t →
      ∃final_,Levels c c m fb own c.page x epoch.tree.fresh 0 z j (bottomRange c layout_ z)
        remaining stack height t final_

def ascend := Routine.seq 62 Up.fit finish

structure Ascended (c post : Config) (m b : Fleet) (own : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t y : Tier (height+1)) (layout_ : ℕ→Layout) (x : Leaf)
    (before mid : Seek.Full) (r : Splice) (u dst : Split.Log.Mem) (remaining : Finset ℕ) : Prop where
  output : (growth c x epoch.tree.fresh epoch.tree.fresh (height+1) t).result=.one y
  root_ : t.1=y.1
  reg : dst.reg 45=.ptr (c.page y.1)
  log : dst.reg 57=.nil
  trace : let z := bottom c x height t
    ∃v l stack trash final_,BottomEdit c post b own epoch fb height t layout_ x mid r u v remaining l ∧
      Suspended c v trash stack ∧
      Preserves (mask own (bottomRange c layout_ z)) (clean v.heap trash) ∧
      trash.length=Seek.count c x (height+1) t ∧
      Finished c c m fb (clean v.heap trash) c.page x epoch.tree.fresh 0 z (z.1,l)
        (bottomRange c layout_ z) remaining trash stack (fresh before.heap) v height t y final_ dst

def ascentTime (c : Config) (epoch : Epoch) (x : Leaf) :=
  Rise.price c epoch x+44*keyTime c epoch x+16

theorem growth_time (state : Hierarchy c m own source epoch fb height nodeX ids layout_) :
    Carry.cost c x epoch.tree.fresh epoch.tree.fresh (height+1) nodeX≤keyTime c epoch x := by
  unfold Carry.cost Carry.grow keyTime
  simp only [Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,state.root_]
  split <;> omega

theorem ascend_runs
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (agenda : Agenda c m own source epoch fb height nodeX ids layout_ x remaining)
    (room : (bottom c x height nodeX).2.arity<2*degree c.exponent) :
    ∃dst y,ascend.Runs u dst (ascentTime c epoch x) (u.size+Rise.cap c epoch x) ∧
      Ascended c post m b own epoch fb height nodeX y layout_ x before mid r u dst remaining := by
  obtain ⟨_,_,_,top⟩ := start_.stack
  obtain ⟨_,prep,guard_⟩ := start_.guarded eq old keys input agenda.apart
  have paid := entries_le state.root_ start_.entered.lessOrGreater (order c x (height+1) nodeX)
  obtain ⟨v,l,call,small_⟩ := small_runs start_.stage prep guard_ top room start_.checked.cached paid
  obtain ⟨j,stack,trash,path_,anchor,count,keep,fwd⟩ := start_.forward state eq degree_ small_
  obtain ⟨final_,levels⟩ := agenda.parents j stack path_
  obtain ⟨dst,y,time,go,charge,ready⟩ := finish_runs (levels.promote keep) fwd anchor
  have total := growth_time (x:=x) state
  have length := count.le.trans (count_le (c:=c) x state.root_)
  have combined := Routine.seq_runs 62 call go
  refine ⟨dst,y,combined.mono ?_ (max_le le_rfl call.output_size),ready.outcome,ready.root_,ready.page_,
    ready.log.trans ((small_.saved 57 (by decide)).trans start_.returned.log),
    v,l,stack,trash,final_,small_,fwd.pending,keep,count,ready⟩
  unfold ascentTime;omega

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
