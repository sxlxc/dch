module

public import DCH.Hull.ChartBucketRisePatchFitScheduledPlan
import Mathlib.Tactic

/-! Run a physical lookup, optional bottom edit, ancestor repair and cleanup. All volatile and persistent claims refer to the same run. -/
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

def Rebuilt (c : Config) (m : Fleet) (own frame source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout)
    (x : Leaf) (i : ℕ) (before : Seek.Full) (extra : Fin 16→Word) (remaining : Finset ℕ) (dst : Up.Wide) :=
  ∃post b mid afterW r q u y w' a,
    let actual := RegisterMap.gather Up.mapRegs dst
    let k := mask dst.heap frame.keys
    let z := bottom c x height t
    let out := Split.inserted c epoch x
    Begun c post m b own frame source epoch fb height t ids layout_ x i before mid afterW extra u r q ∧
    FitReturn c post m b own frame source epoch fb height t y layout_ x before mid r u actual remaining ∧
    InPlace c post m b own source epoch fb height t y layout_ x u.heap k ∧
    Snapshot post epoch out height y ∧ Display post b (mask k (images post b)) fb (height+1) y w' ∧
    Reopened (reopen post y.1) b k source out fb w' ∧
    Hierarchy (reopen post y.1) b k source out fb height y (inventory c own ids layout_)
      (Function.update layout_ z.1 a) ∧
    actual.reg 45=.ptr (post.page y.1) ∧ actual.reg 57=.nil

theorem StoredTree.rebuild
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (logical : Packet.Current c epoch)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (fit_ : ReturnedFit c m own frame source epoch fb height nodeX ids layout_ x i before extra
      (ancestors c layout_ marks x height nodeX ∅) dst') :
    Rebuilt c m own frame source epoch fb height nodeX ids layout_ x i before extra
      (ancestors c layout_ marks x height nodeX ∅) dst' := by
  obtain ⟨plan,quiet,resting⟩ := tree_.plan old stable logical eq dis x
  obtain ⟨post,b,mid,afterW,r,q,u,y,w',start_,made,done,info,visible,opened,regs⟩ :=
    fit_.reopened tree_.ready eq dis degree_ old stable keys input plan.agenda logical tree_.active quiet
  obtain ⟨a,ready⟩ := done.hierarchy made start_ tree_.ready eq dis old keys input plan.agenda.apart logical resting
  exact ⟨post,b,mid,afterW,r,q,u,y,w',a,start_,made,done,info,visible,opened,ready,regs⟩

theorem StoredTree.route_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (before : Seek.Full) (extra : Fin 16→Word) (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (logical : Packet.Current c epoch)
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (keys : Preserves source (frozen c m own)) (labels : Catalog c source epoch fb) (x : Leaf)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (onSplit : Local) :
    let remaining := ancestors c layout_ marks x height nodeX ∅
    (∃dst,(routed onSplit).Runs (before.extend extra) dst (directTime N M c epoch x) (peak before c epoch x) ∧
       ((Exact c m own frame source epoch fb height nodeX ids layout_ x w dst ∧
         StoredTree c m own source (Split.inserted c epoch x) fb ids layout_ marks height nodeX) ∨
        Rebuilt c m own frame source epoch fb height nodeX ids layout_ x i before extra remaining dst)) ∨
    (∃v,Continuation before extra v (directTime N M c epoch x) (peak before c epoch x) ∧
      Forked c m own frame source epoch fb height nodeX ids layout_ x i before extra remaining v) := by
  have state := tree_.ready
  have plan := (tree_.plan old stable logical eq dis x).1
  obtain ⟨stop,go,out⟩ := begin_runs limit compareTime before extra eq dis old stable state keys labels
    x input query atNode side degree_
  rcases out with hit|⟨post,b,mid,afterW,r,q,start_⟩
  · have next := hit.2.2.2.2.1
    refine Or.inl ⟨stop,(go.on_hit hit.1 _).mono (by unfold directTime;omega) (Nat.le_add_right ..),
      Or.inl ⟨hit,next,tree_.zones,tree_.pages,?_⟩⟩
    rw [next.root_,←state.root_];exact tree_.active
  by_cases full : 2*degree c.exponent≤(bottom c x height nodeX).2.arity
  · exact Or.inr (start_.cut_route go state eq degree_ old keys input plan.agenda positive full)
  obtain ⟨dst,y,run,answer⟩ := fit_return_runs start_ state eq dis degree_ old keys input plan (Nat.lt_of_not_ge full)
  obtain ⟨_,_,_,top⟩ := start_.stack
  have below : Up.check.target (RegisterMap.gather Up.mapRegs stop)=
      some (decide (2*degree c.exponent≤(bottom c x height nodeX).2.arity)) := top.full
  rw [decide_eq_false full] at below
  let overflow := Routine.seq 62 Rise.divide onSplit
  have body := Routine.branch_runs (P:=overflow) (Q:=ascend) below run
  have wide := RegisterMap.runs (Routine.branch Up.check overflow ascend) Up.mapRegs stop.reg body
  rw [RegisterMap.store_gather] at wide
  have size := start_.size.trans (Nat.add_le_add_left (count_le (c:=c) x state.root_) _)
  refine Or.inl ⟨_,(go.on_miss start_.entered.lessOrGreater wide).mono ?_ ?_,
    Or.inr (tree_.rebuild eq dis old stable logical degree_ keys input ⟨_,_,_,_,_,_,_,y,start_,?_⟩)⟩
  · unfold directTime;omega
  · unfold peak;omega
  · rw [RegisterMap.gather_store];exact answer

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
