module

public import DCH.Hull.ChartBucketRisePatchCascadeComplete
import Mathlib.Tactic

/-! Execute from the first arity comparison to the actual root and the complete split log. -/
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


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}

theorem unwind_runs
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (plan : Schedule c m own source epoch fb ids layout_ x height nodeX remaining (surround before frame))
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤(bottom c x height nodeX).2.arity) :
    ∃dst,unwind.Runs u dst (Rise.price c epoch x+1+tailCost c epoch x)
      (u.size+Rise.cap c epoch x+tailCost c epoch x) ∧ Closed c m fb epoch x height nodeX dst frame := by
  obtain ⟨_,_,_,top⟩ := start_.stack
  have clear := plan.apart.protected start_.writable old keys
  obtain ⟨_,prep,guard_⟩ := start_.guarded eq old keys input clear
  have paid := entries_le state.root_ start_.entered.lessOrGreater (order c x (height+1) nodeX)
  obtain ⟨v,l,k',p,d,call,made⟩ := cut_runs start_.stage prep guard_ top positive full start_.checked.cached paid
  have intact := guard_.safe.trans (Payload.kept made.fixed_.outside)
  obtain ⟨dst,go,done⟩ := resumePath_runs start_ state eq degree_ plan made intact dis old positive
  have bound := call.output_size
  exact ⟨dst,(Routine.seq_runs 62 call go).mono le_rfl (by omega),done⟩

def program : Up.WideProg := direct unwind
def budget (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  directTime N M c epoch x+1+tailCost c epoch x
def room (before : Seek.Full) (c : Config) (epoch : Epoch) (x : Leaf) :=
  peak before c epoch x+tailCost c epoch x

theorem on_split
    (go : Execution (before.extend extra) stop (Seek.bound N M c epoch x+196)
      (before.size+12+keyTime c epoch x) (order c x (height+1) nodeX=.eq))
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra (RegisterMap.gather Up.mapRegs stop) r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (plan : Schedule c m own source epoch fb ids layout_ x height nodeX remaining (surround before frame))
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤(bottom c x height nodeX).2.arity) :
    ∃dst,program.Runs (before.extend extra) dst (budget N M c epoch x) (room before c epoch x) ∧
      Closed c m fb epoch x height nodeX (RegisterMap.gather Up.mapRegs dst) frame := by
  obtain ⟨dst,run,done⟩ := unwind_runs start_ state eq degree_ dis old keys input plan positive full
  obtain ⟨_,_,_,top⟩ := start_.stack
  have test : Up.check.target (RegisterMap.gather Up.mapRegs stop)=
      some (decide (2*degree c.exponent≤(bottom c x height nodeX).2.arity)) := top.full
  rw [decide_eq_true full] at test
  have body := Routine.branch_runs (P:=unwind) (Q:=ascend) test run
  have wide := RegisterMap.runs (Routine.branch Up.check unwind ascend) Up.mapRegs stop.reg body
  rw [RegisterMap.store_gather] at wide
  have size := start_.size.trans (Nat.add_le_add_left (count_le (c:=c) x state.root_) _)
  refine ⟨_,(go.on_miss start_.entered.lessOrGreater wide).mono ?_ ?_,?_⟩
  · unfold budget directTime ascentTime;omega
  · unfold room peak;omega
  · rw [RegisterMap.gather_store];exact done


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
