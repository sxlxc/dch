module

public import DCH.Hull.ChartBucketRiseTreeFrame
public import DCH.Hull.ChartBucketSeekBound
public import DCH.Hull.ChartBucketRisePatchSeek
import Mathlib.Tactic

/-! Starting a repeated update at any positive height. The search either clears the
path and returns a writable tree, or enrolls the missing leaf and pops the
first frame. The caller supplies only a represented tree and query ports. -/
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


theorem enter_wide (s u : Seek.Full) (old : Archive c s.heap m epoch q fb) (term : Terms c s.heap fb (height+1) nodeX)
    (unused : ¬c.active (epoch.tree.fresh+1)) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (done : Decided c fb height nodeX x i s u) (zero : u.reg (ξ 46)=.scalar 0)
    (miss : order c x (height+1) nodeX≠.eq) :
    ∃v post b q',Seek.enter.Runs u v 167 (u.size+11) ∧ Entered c epoch fb (frozen c m u.heap) m height nodeX x i s v post b q' ∧
      ∃l,Arrived c (height+1) nodeX x i s u ∧
        Allocated c epoch fb (frozen c m u.heap) m x (aim c x (height+1) nodeX) l i
          (order c x (height+1) nodeX) (Seek.small u) (Seek.small v) post b q' := by
  obtain ⟨l,seat⟩ := hit_seat term x
  have reached := arrive done
  obtain ⟨wide,keys⟩ := widen (LeafPage.lift_archive old reached.before)
  obtain ⟨r,post,b,q',run,made⟩ := allocate_runs (Seek.small u) wide
    unused (seat.mono reached.before) (input.mono keys) reached.key reached.page reached.compare zero
  let v := RegisterMap.store (Fin.natAddEmb PageKeyMachine.Width) u.reg r
  have full : Seek.enter.Runs u v 167 (u.size+11) := by
    have lift := RegisterMap.runs Seek.allocate (Fin.natAddEmb PageKeyMachine.Width) u.reg run
    unfold Seek.small at lift;rw [RegisterMap.store_gather] at lift;exact lift
  have low : Seek.small v=r := RegisterMap.gather_store ..
  have built : Allocated c epoch fb (frozen c m u.heap) m x (aim c x (height+1) nodeX) l i (order c x (height+1) nodeX) (Seek.small u) (Seek.small v) post b q' :=
    low.symm ▸ made
  obtain ⟨a,z,leaf,_,out⟩ := built.fresh
  have same : z.heap=v.heap := out
  have st : post.potential b (LeafPage.leaf (First.reserve epoch) x)≤c.potential m epoch :=
    by have cost := leaf.cost;rw [Nat.add_comm _ 147] at cost;exact Nat.le_of_add_le_add_left cost
  have reg : v.reg (ξ 28)=u.reg (ξ 28) := built.saved 28 (by decide) (by decide)
  refine ⟨v,post,b,q',full,⟨miss,⟨u,l,reached,built⟩,?_,
    (built.saved 26 (by decide) (by decide)).trans reached.degree,
    fun j row rd => built.before _ _ (reached.before j row rd),by rw [←same];exact leaf.archive,
    First.continuation leaf,st⟩,l,reached,built⟩
  rw [reg];exact reached.stack.mono (NavigationSpliceRepack.projected built.before)

def descend : Up.WideProg := .seq (Up.port 46) (Seek.enter.bank 16)
  (RegisterMap.program Up.start Up.mapRegs)
def select : Up.WideProg := .seq (Up.port 46) (Up.search.bank 16)
  (.branch Up.same (clearFull.bank 16) descend)

def through (next : Up.WideProg) : Up.WideProg := .seq (Up.port 46) (Up.search.bank 16)
  (.branch Up.same (clearFull.bank 16) (.seq (Up.port 46) descend next))

structure Execution (before dst : Up.Wide) (time peak : ℕ) (hit : Prop) : Prop where
  call : select.Runs before dst time peak
  on_hit : hit → ∀pass,(through pass).Runs before dst time peak
  on_miss : ¬hit → ∀{pass : Up.WideProg} {end_ : Up.Wide} {n m : ℕ},pass.Runs dst end_ n m →
    (through pass).Runs before end_ (time+1+n) (max peak m)

def Selected (c : Config) (m : Fleet) (own frame source : Rows 6) (epoch : Epoch) (fb : Row)
    (height : ℕ) (t : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout) (x : Leaf)
    (i : ℕ) (w : Word) (before : Seek.Full) (extra : Fin 16→Word) (dst : Up.Wide) :=
  (order c x (height+1) t=.eq ∧ dst.heap=own ∪ frame ∧
    Archive c own m (Split.inserted c epoch x) (frozen c m own) fb ∧
    Stream.Stable c own m (Split.inserted c epoch x) fb w ∧
    Hierarchy c m own source (Split.inserted c epoch x) fb height t ids layout_ ∧
    c.potential m (Split.inserted c epoch x)=c.potential m epoch) ∨
  ∃u v : Seek.Full,∃post b q',v.size≤before.size+12+count c x (height+1) t ∧
    Entered c epoch fb (frozen c m u.heap) m height t x i before v post b q' ∧
    (∃l,Arrived c (height+1) t x i before u ∧
      Allocated c epoch fb (frozen c m u.heap) m x (aim c x (height+1) t) l i
        (order c x (height+1) t) (Seek.small u) (Seek.small v) post b q') ∧
    Up.SearchStack c x height t before u v extra (RegisterMap.gather Up.mapRegs dst) ∧
    Up.Returned c x height t (Up.take v extra) (RegisterMap.gather Up.mapRegs dst)

theorem select_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (before : Seek.Full) (extra : Fin 16→Word) (eq : before.heap=own ∪ frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (keys : Preserves source (frozen c m own)) (x : Leaf)
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (query : before.reg (ξ 22)=.ptr i) (atNode : before.reg (ξ 20)=c.root)
    (side : before.reg (ξ 21)=w) (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃dst,Execution (before.extend extra) dst (Seek.bound N M c epoch x+196)
      (before.size+12+keyTime c epoch x) (order c x (height+1) nodeX=.eq) ∧
      Selected c m own frame source epoch fb height nodeX ids layout_ x i w before extra dst := by
  have keep : Preserves own before.heap := by rw [eq];exact First.retain _ _
  have archive := LeafPage.lift_archive old keep
  have ready := Split.Log.extended stable keep
  have root_ := state.root_
  obtain ⟨a,first,found,zero,test⟩ := Up.search_runs limit compareTime before archive ready root_
    x (input.mono keys) query atNode side extra
  have start_ := Up.search.bank_runs extra first
  have cap := first.output_size
  have size : (a.extend extra).size=a.size := rfl
  have pay := expense_le (c:=c) N x root_
  have len := count_le (c:=c) x root_
  by_cases hit : order c x (height+1) nodeX=.eq
  · rw [decide_eq_true hit] at test
    obtain ⟨z,call,heap⟩ := clearFull_runs found
    have branch := Routine.branch_runs (P:=clearFull.bank 16) (Q:=descend) test (clearFull.bank_runs extra call)
    have both := Routine.seq_runs (Up.port 46) start_ branch
    refine ⟨z.extend extra,⟨both.mono (by unfold Up.searchTime price Seek.bound;omega) (by omega),?_,
      fun false_ => (false_ hit).elim⟩,
      Or.inl ⟨hit,heap.trans eq,?_,?_,state.hit hit,?_⟩⟩
    · intro _ pass
      have branch_ := Routine.branch_runs (P:=clearFull.bank 16)
        (Q:=Routine.seq (Up.port 46) descend pass) test (clearFull.bank_runs extra call)
      exact (Routine.seq_runs (Up.port 46) start_ branch_).mono
        (by unfold Up.searchTime price Seek.bound;omega) (by omega)
    · rw [inserted_hit root_ state.layers.cached hit];exact First.reserve_ok old
    · rw [inserted_hit root_ state.layers.cached hit]
      obtain ⟨d,r,held,away⟩ := stable.footprint
      exact ⟨d,⟨r.hierarchy,r.links⟩,held,away⟩
    · rw [inserted_hit root_ state.layers.cached hit];rfl
  rw [decide_eq_false hit] at test
  have terms_ := (attach keep old state).layers.terms
  have unused : ¬c.active (epoch.tree.fresh+1) := fun bad => by have := state.limit _ bad;omega
  obtain ⟨v,post,b,q',call,entry,exact_⟩ := enter_wide before a archive terms_ unused (input.mono keys) found zero hit
  obtain ⟨z,go,done⟩ := Up.start_runs entry degree_ extra
  have stack : Up.SearchStack c x height nodeX before a v extra z := by
    obtain ⟨_,_,made⟩ := exact_
    exact ⟨Up.search_fresh limit compareTime before archive ready root_ x (input.mono keys)
      query atNode side first,made.saved 28 (by decide) (by decide),go⟩
  rw [←Up.view] at go
  have finish := RegisterMap.runs Up.start Up.mapRegs (v.extend extra).reg go
  rw [RegisterMap.store_gather] at finish
  have path_ := Routine.seq_runs (Up.port 46) (Seek.enter.bank_runs extra call) finish
  have branch := Routine.branch_runs (P:=clearFull.bank 16) (Q:=descend) test path_
  have both := Routine.seq_runs (Up.port 46) start_ branch
  have room := call.output_size
  refine ⟨_,⟨both.mono (by unfold Up.searchTime price Seek.bound;omega) (by omega),
    fun bad => (hit bad).elim,?_⟩,
    Or.inr ⟨a,v,post,b,q',by omega,entry,exact_,?_⟩⟩
  · intro _ pass end_ n m follow
    have branch_ := Routine.branch_runs (P:=clearFull.bank 16)
      (Q:=Routine.seq (Up.port 46) descend pass) test (Routine.seq_runs (Up.port 46) path_ follow)
    exact (Routine.seq_runs (Up.port 46) start_ branch_).mono
      (by unfold Up.searchTime price Seek.bound;omega) (by omega)
  rw [RegisterMap.gather_store]
  exact ⟨stack,done⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
