module

public import DCH.Hull.ChartBucketRisePatchRest
import Mathlib.Tactic

/-! A single executable endpoint handler through comparison, recovery or insertion, bottom fit, all ancestor repairs, and scratch reclamation. The overflow continuation is selected by the physical fullness test. -/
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

def direct (overflow : Local) : Up.WideProg := through
  (RegisterMap.program (Routine.branch Up.check overflow ascend) Up.mapRegs)

def directTime (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  Seek.bound N M c epoch x+198+ascentTime c epoch x

def ReturnedOne (c : Config) (m : Fleet) (own frame source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout)
    (x : Leaf) (i : ℕ) (before : Seek.Full) (extra : Fin 16→Word) (remaining : Finset ℕ) (dst : Up.Wide) :=
  ∃post b mid afterW r q u y,
    Begun c post m b own frame source epoch fb height t ids layout_ x i before mid afterW extra u r q ∧
    Ascended c post m b own epoch fb height t y layout_ x before mid r u
      (RegisterMap.gather Up.mapRegs dst) remaining

theorem Begun.direct_runs
    (go : Execution (before.extend extra) stop (Seek.bound N M c epoch x+196)
      (before.size+12+keyTime c epoch x) (order c x (height+1) nodeX=.eq))
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW
      extra (RegisterMap.gather Up.mapRegs stop) r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (old : Archive c own m epoch (frozen c m own) fb)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (agenda : Agenda c m own source epoch fb height nodeX ids layout_ x remaining)
    (room : (bottom c x height nodeX).2.arity<2*degree c.exponent) (overflow : Local) :
    ∃dst,(direct overflow).Runs (before.extend extra) dst (directTime N M c epoch x) (peak before c epoch x) ∧
      ReturnedOne c m own frame source epoch fb height nodeX ids layout_ x i before extra remaining dst := by
  obtain ⟨dst,y,run,out⟩ := ascend_runs start_ state eq degree_ old keys input agenda room
  obtain ⟨_,_,_,top⟩ := start_.stack
  have below : Up.check.target (RegisterMap.gather Up.mapRegs stop)=
      some (decide (2*degree c.exponent≤(bottom c x height nodeX).2.arity)) := top.full
  rw [decide_eq_false (Nat.not_le.mpr room)] at below
  have body := Routine.branch_runs (P:=overflow) (Q:=ascend) below run
  have wide := RegisterMap.runs (Routine.branch Up.check overflow ascend) Up.mapRegs stop.reg body
  rw [RegisterMap.store_gather] at wide
  have size := start_.size.trans (Nat.add_le_add_left (count_le (c:=c) x state.root_) _)
  refine ⟨_,(go.on_miss start_.entered.lessOrGreater wide).mono ?_ ?_,post,b,mid,afterW,r,q,_,y,start_,?_⟩
  · unfold directTime;omega
  · unfold peak;omega
  · rw [RegisterMap.gather_store];exact out

theorem direct_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (before : Seek.Full) (extra : Fin 16→Word) (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (keys : Preserves source (frozen c m own)) (labels : Catalog c source epoch fb) (x : Leaf)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (agenda : order c x (height+1) nodeX≠.eq →
      Agenda c m own source epoch fb height nodeX ids layout_ x remaining ∧
      (bottom c x height nodeX).2.arity<2*degree c.exponent) (overflow : Local) :
    ∃dst,(direct overflow).Runs (before.extend extra) dst (directTime N M c epoch x) (peak before c epoch x) ∧
      (Exact c m own frame source epoch fb height nodeX ids layout_ x w dst ∨
       ReturnedOne c m own frame source epoch fb height nodeX ids layout_ x i before extra remaining dst) := by
  obtain ⟨stop,go,out⟩ := begin_runs limit compareTime before extra eq dis old stable state keys labels
    x input query atNode side degree_
  rcases out with hit|⟨_,_,_,_,_,_,start_⟩
  · exact ⟨stop,(go.on_hit hit.1 _).mono (by unfold directTime;omega) (Nat.le_add_right ..),Or.inl hit⟩
  obtain ⟨agenda,room⟩ := agenda start_.entered.lessOrGreater
  obtain ⟨dst,run,made⟩ := start_.direct_runs go state eq degree_ old keys input agenda room overflow
  exact ⟨dst,run,Or.inr made⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
