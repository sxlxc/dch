module

public import DCH.Hull.ChartBucketRiseTreeRepair
import Mathlib.Tactic

/-! A costed endpoint command starting from the caller's real input ports.
The only remaining operations on a miss are propagation through the saved
ancestors, split publication and cleanup. No staged page or prepared
repair is an input to this theorem. -/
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

variable {ids : Finset ℕ} {layout_ : ℕ→Layout}

variable {before inter : Seek.Full} {final_ : Up.Wide} {extra : Fin 16→Word} {N M : ℕ}
local notation "ξ" => NavigationRoute.port


def fixWide : Up.WideProg := RegisterMap.program fix Up.mapRegs
def stepProgram := through fixWide
def stepWith (pass : Up.WideProg) := through (Routine.seq (Up.port 46) fixWide pass)

def expense (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  Seek.bound N M c epoch x+197+Rise.price c epoch x
def peak (s : Seek.Full) (c : Config) (epoch : Epoch) (x : Leaf) :=
  s.size+12+keyTime c epoch x+Rise.cap c epoch x

structure Step (before dst : Up.Wide) (time space : ℕ) (hit : Prop) : Prop where
  run : stepProgram.Runs before dst time space
  on_hit : hit → ∀pass,(stepWith pass).Runs before dst time space
  on_miss : ¬hit → ∀{pass : Up.WideProg} {end_ : Up.Wide} {n m : ℕ},pass.Runs dst end_ n m →
    (stepWith pass).Runs before end_ (time+1+n) (max space m)

def Repaired (c : Config) (m : Fleet) (own frame source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout) (x : Leaf)
    (i : ℕ) (w : Word) (before : Seek.Full) (extra : Fin 16→Word) (dst : Up.Wide) :=
  Exact c m own frame source epoch fb height t ids layout_ x w dst ∨
    let z := bottom c x height t
    ∃post b mid afterW r q u,Begun c post m b own frame source epoch fb height t ids layout_ x i
      before mid afterW extra u r q ∧ Fixed c post epoch fb x z (order c x (height+1) t)
        (layout_ z.1) r u (RegisterMap.gather Up.mapRegs dst) (b (c.page z.1))
        ((mask mid.heap own.keys).keys∪images post b)

theorem step_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (before : Seek.Full) (extra : Fin 16→Word) (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (keys : Preserves source (frozen c m own)) (labels : Catalog c source epoch fb) (x : Leaf)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) :
    ∃dst,Step (before.extend extra) dst (expense N M c epoch x) (peak before c epoch x)
        (order c x (height+1) nodeX=.eq) ∧
      Repaired c m own frame source epoch fb height nodeX ids layout_ x i w before extra dst := by
  obtain ⟨first,go,outcome⟩ := begin_runs limit compareTime before extra eq dis old stable state keys labels
    x input query atNode side degree_
  rcases outcome with hit | ⟨post,b,mid,afterW,r,q,begun⟩
  · have charge : Seek.bound N M c epoch x+196≤expense N M c epoch x := by unfold expense;omega
    have cap : before.size+12+keyTime c epoch x≤peak before c epoch x := Nat.le_add_right ..
    exact ⟨first,⟨(go.on_hit hit.1 _).mono charge cap,
      fun _ _ => (go.on_hit hit.1 _).mono charge cap,fun miss => (miss hit.1).elim⟩,Or.inl hit⟩
  obtain ⟨_,_,_,top⟩ := begun.stack
  have miss := begun.entered.lessOrGreater
  have paid := entries_le state.root_ miss (order c x (height+1) nodeX)
  obtain ⟨v,call,made⟩ := fix_runs begun.stage top positive begun.checked.cached paid
  have wide := RegisterMap.runs fix Up.mapRegs first.reg call
  rw [RegisterMap.store_gather] at wide
  have size := begun.size.trans (Nat.add_le_add_left (count_le (c:=c) x state.root_) _)
  refine ⟨_,⟨(go.on_miss miss wide).mono ?_ ?_,fun bad => (miss bad).elim,?_⟩,
    Or.inr ⟨post,b,mid,afterW,r,q,_,begun,?_⟩⟩
  · unfold expense;omega
  · unfold peak;omega
  · intro _ pass end_ n m follow
    have both := Routine.seq_runs (Up.port 46) wide follow
    exact (go.on_miss miss both).mono (by unfold expense;omega) (by unfold peak;omega)
  · rw [RegisterMap.gather_store];exact made

theorem repeat_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (before : Seek.Full) (extra : Fin 16→Word)
    (old : Adapter.Opened c m before.heap frame epoch fb source w) (x : Leaf)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (positive : 0<degree c.exponent) :
    let base := mask before.heap frame.keys
    ∃height nodeX ids layout_ dst,
      Hierarchy c m base source epoch fb height nodeX ids layout_ ∧
      Step (before.extend extra) dst (expense N M c epoch x) (peak before c epoch x)
        (order c x (height+1) nodeX=.eq) ∧
      Repaired c m base frame source epoch fb height nodeX ids layout_ x i w before extra dst := by
  obtain ⟨_,_,_,_,state⟩ := from_again old.again
  obtain ⟨eq,dis⟩ := extracted old.keep
  obtain ⟨dst,call,made⟩ := step_runs limit compareTime before extra eq dis old.archive old.stable state
    old.payload old.keys_ x input query atNode side degree_ positive
  exact ⟨_,_,_,_,dst,state,call,made⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
