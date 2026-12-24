module

public import DCH.Hull.ChartBucketRisePatchDeferred
import Mathlib.Tactic

/-! One execution from a represented tree. Lookup and fitting insertions return directly. An overflow supplies the actual split and resumes in the same register bank. -/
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


def Forked (c : Config) (m : Fleet) (own frame source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout)
    (x : Leaf) (i : ℕ) (before : Seek.Full) (extra : Fin 16→Word)
    (remaining : Finset ℕ) (v : Split.Log.Mem) :=
  let z := bottom c x height t
  ∃post b mid afterW r q u l k' p d next rest trash final_,
    Begun c post m b own frame source epoch fb height t ids layout_ x i before mid afterW extra u r q ∧
    BottomCut c post b own epoch fb height t layout_ x mid r u v remaining l k' p d ∧
    Path c m own source epoch fb ids layout_ x 0 z next rest height t ∧
    AnchorLive v trash (fresh before.heap) ∧
    trash.length=Seek.count c x (height+1) t ∧
    Preserves (mask own (bottomRange c layout_ z)) (clean v.heap trash) ∧
    Levels c c m fb (clean v.heap trash) c.page x epoch.tree.fresh 0 z next
      (bottomRange c layout_ z) remaining rest height t final_ ∧
    Deferred c fb x epoch.tree.fresh next 0 z (z.1,l) (epoch.tree.fresh+2,k')
      (Function.update c.page (epoch.tree.fresh+2) p) remaining trash rest v (layout_ z.1).descriptor d

def routed (onSplit : Local) := direct (Routine.seq 62 Rise.divide onSplit)

structure Continuation (before : Seek.Full) (extra : Fin 16→Word) (v : Split.Log.Mem)
    (limit cap : ℕ) : Prop where
  resume : ∀{onSplit : Local} {dst : Split.Log.Mem} {time space},
    onSplit.Runs v dst time space → ∃w,
      (routed onSplit).Runs (before.extend extra) w (limit+1+time) (max cap space) ∧
      RegisterMap.gather Up.mapRegs w=dst

theorem Begun.cut_route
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
    (positive : 0<degree c.exponent) (full : 2*degree c.exponent≤(bottom c x height nodeX).2.arity) :
    ∃v,Continuation before extra v (directTime N M c epoch x) (peak before c epoch x) ∧
      Forked c m own frame source epoch fb height nodeX ids layout_ x i before extra remaining v := by
  obtain ⟨_,_,_,top⟩ := start_.stack
  obtain ⟨_,prep,guard_⟩ := start_.guarded eq old keys input agenda.apart
  have paid := entries_le state.root_ start_.entered.lessOrGreater (order c x (height+1) nodeX)
  obtain ⟨v,l,k',p,d,call,cut_⟩ := cut_runs start_.stage prep guard_ top positive full start_.checked.cached paid
  obtain ⟨next,rest,trash,path_,anchor,count,keep,fwd⟩ := start_.deferred state eq degree_ cut_
  obtain ⟨final_,levels⟩ := agenda.parents next rest path_
  refine ⟨v,⟨?_⟩,post,b,mid,afterW,r,q,_,l,k',p,d,next,rest,trash,final_,
    start_,cut_,path_,anchor,count,keep,levels.promote keep,fwd⟩
  intro onSplit dst time space run
  have test : Up.check.target (RegisterMap.gather Up.mapRegs stop)=
      some (decide (2*degree c.exponent≤(bottom c x height nodeX).2.arity)) := top.full
  rw [decide_eq_true full] at test
  have body := Routine.branch_runs (P:=Routine.seq 62 Rise.divide onSplit) (Q:=ascend) test
    (Routine.seq_runs 62 call run)
  have wide := RegisterMap.runs _ Up.mapRegs stop.reg body
  rw [RegisterMap.store_gather] at wide
  have size := start_.size.trans (Nat.add_le_add_left (count_le (c:=c) x state.root_) _)
  refine ⟨_,(go.on_miss start_.entered.lessOrGreater wide).mono ?_ ?_,RegisterMap.gather_store ..⟩
  · unfold directTime ascentTime;omega
  · unfold peak;omega

theorem route_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (before : Seek.Full) (extra : Fin 16→Word) (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (access : Accessible c m own source epoch fb height nodeX ids layout_)
    (keys : Preserves source (frozen c m own)) (labels : Catalog c source epoch fb) (x : Leaf)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) (onSplit : Local) :
    ∃remaining,Agenda c m own source epoch fb height nodeX ids layout_ x remaining ∧
      ((∃dst,(routed onSplit).Runs (before.extend extra) dst (directTime N M c epoch x) (peak before c epoch x) ∧
        ((Exact c m own frame source epoch fb height nodeX ids layout_ x w dst ∧
          Accessible c m own source (Split.inserted c epoch x) fb height nodeX ids layout_) ∨
         (ReturnedOne c m own frame source epoch fb height nodeX ids layout_ x i before extra remaining dst ∧
          Reclaimed c own frame source epoch x (bottom c x height nodeX) layout_ remaining before.heap dst.heap))) ∨
       (∃v,Continuation before extra v (directTime N M c epoch x) (peak before c epoch x) ∧
         Forked c m own frame source epoch fb height nodeX ids layout_ x i before extra remaining v)) := by
  have state := access.ready
  obtain ⟨_,usable⟩ := access.passive
  obtain ⟨remaining,agenda⟩ := usable.agenda state x
  refine ⟨remaining,agenda,?_⟩
  obtain ⟨stop,go,out⟩ := begin_runs limit compareTime before extra eq dis old stable state keys labels
    x input query atNode side degree_
  rcases out with hit|⟨_,_,_,_,_,_,start_⟩
  · exact Or.inl ⟨stop,(go.on_hit hit.1 _).mono (by unfold directTime;omega) (Nat.le_add_right ..),
      Or.inl ⟨hit,hit.2.2.2.2.1,access.passive⟩⟩
  by_cases full : 2*degree c.exponent≤(bottom c x height nodeX).2.arity
  · exact Or.inr (start_.cut_route go state eq degree_ old keys input agenda positive full)
  obtain ⟨dst,run,made⟩ := start_.direct_runs go state eq degree_ old keys input agenda
    (Nat.lt_of_not_ge full) (Routine.seq 62 Rise.divide onSplit)
  refine Or.inl ⟨dst,run,Or.inr ⟨made,?_⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,begun,answer⟩ := made
  exact answer.reclaim begun state eq dis degree_ agenda.apart

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
