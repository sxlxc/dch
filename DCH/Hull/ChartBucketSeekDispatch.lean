module

public import DCH.Hull.ChartBucketSeekAllocate
import Mathlib.Tactic

/-! One routine handles every endpoint on a positive-height directory.
An equal key returns immediately. Otherwise the upward pass starts
with a registered terminal pair in comparison order and the actual
parent stack. No parent or split queue is supplied by the caller. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open scoped Classical
local notation "p" => NavigationRoute.port

def small (s : Full) : PairPage.Mem := RegisterMap.gather (Fin.natAddEmb PageKeyMachine.Width) s
def enter := RegisterMap.program allocate (Fin.natAddEmb PageKeyMachine.Width)
def insert := dispatch enter
def work (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  bound N M c epoch x+167

variable {c : Config} {q : Rows 6} {epoch : Epoch} {k : ℕ} {fb : Row}
    {m : Fleet} {i N M : ℕ} {w : Word} {x : Leaf} {t : Sentinels.Symbolic.Tree (k+1)}

structure Entered (c : Config) (epoch : Epoch) (fb : Row) (q : Rows 6) (m : Fleet)
    (k : ℕ) (t : Sentinels.Symbolic.Tree (k+1)) (x : Leaf) (i : ℕ) (s v : Full)
    (post : Config) (b : Fleet) (q' : Rows 6) : Prop where
  lessOrGreater : order c x (k+1) t≠.eq
  steps : ∃u l,Arrived c (k+1) t x i s u ∧
    Allocated c epoch fb q m x (aim c x (k+1) t) l i (order c x (k+1) t) (small u) (small v) post b q'
  stack : HierarchySeekMachine.Stack (Locate.addr c) (Arena.project v.heap) (v.reg (p 28))
    (frames c x (k+1) t)
  degree : v.reg (p 26)=s.reg (p 26)
  preserved : Preserves s.heap v.heap
  archive : Archive post v.heap b (LeafPage.leaf (First.reserve epoch) x) q' fb
  continuation : Continuation c post q q' fb
  assets : post.potential b (LeafPage.leaf (First.reserve epoch) x)≤c.potential m epoch

theorem enter_runs (s u : Full) (old : Archive c s.heap m epoch q fb) (term : Terms c s.heap fb (k+1) t)
    (unused : ¬c.active (epoch.tree.fresh+1)) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (done : Decided c fb k t x i s u) (zero : u.reg (p 46)=.scalar 0)
    (miss : order c x (k+1) t≠.eq) :
    ∃v post b q',enter.Runs u v 167 (u.size+11) ∧ Entered c epoch fb q m k t x i s v post b q' := by
  obtain ⟨l,seat⟩ := hit_seat term x
  have reached := arrive done
  obtain ⟨r,post,b,q',run,made⟩ := allocate_runs (small u) (LeafPage.lift_archive old reached.before)
    unused (seat.mono reached.before) input reached.key reached.page reached.compare zero
  let v := RegisterMap.store (Fin.natAddEmb PageKeyMachine.Width) u.reg r
  have full : enter.Runs u v 167 (u.size+11) := by
    have lift := RegisterMap.runs allocate (Fin.natAddEmb PageKeyMachine.Width) u.reg run
    unfold small at lift;rw [RegisterMap.store_gather] at lift;exact lift
  have low : small v=r := RegisterMap.gather_store ..
  have built : Allocated c epoch fb q m x (aim c x (k+1) t) l i (order c x (k+1) t) (small u) (small v) post b q' :=
    low.symm ▸ made
  obtain ⟨a,z,leaf,_,out⟩ := built.fresh
  have same : z.heap=v.heap := out
  have st : post.potential b (LeafPage.leaf (First.reserve epoch) x)≤c.potential m epoch :=
    by have cost := leaf.cost;rw [Nat.add_comm _ 147] at cost;exact Nat.le_of_add_le_add_left cost
  have reg : v.reg (p 28)=u.reg (p 28) := built.saved 28 (by decide) (by decide)
  refine ⟨v,post,b,q',full,miss,⟨u,l,reached,built⟩,?_,
    (built.saved 26 (by decide) (by decide)).trans reached.degree,
    fun j row rd => built.before _ _ (reached.before j row rd),by rw [←same];exact leaf.archive,
    First.continuation leaf,st⟩
  rw [reg];exact reached.stack.mono (NavigationSpliceRepack.projected built.before)

def Output (c : Config) (epoch : Epoch) (fb : Row) (q : Rows 6) (m : Fleet)
    (k : ℕ) (t : Sentinels.Symbolic.Tree (k+1)) (x : Leaf) (i : ℕ) (w : Word) (s v : Full) :=
  (order c x (k+1) t=.eq ∧ v.heap=s.heap ∧ Archive c v.heap m (Split.inserted c epoch x) q fb ∧
    Stream.Stable c v.heap m (Split.inserted c epoch x) fb w ∧
    c.potential m (Split.inserted c epoch x)=c.potential m epoch) ∨
  ∃post b q',Entered c epoch fb q m k t x i s v post b q'

theorem insert_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Full) (old : Archive c s.heap m epoch q fb) (ready : Stream.Stable c s.heap m epoch fb w)
    (root : epoch.tree.root=.live (k+1) t) (cached : Cached epoch.tree.extents (k+1) t)
    (term : Terms c s.heap fb (k+1) t) (unused : ¬c.active (epoch.tree.fresh+1))
    (x : Leaf) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (p 22)=.ptr i) (atNode : s.reg (p 20)=c.root) (side : s.reg (p 21)=w) :
    ∃v,insert.Runs s v (work N M c epoch x) (s.size+12+keyTime c epoch x) ∧
      Output c epoch fb q m k t x i w s v := by
  by_cases hit : order c x (k+1) t=.eq
  · obtain ⟨v,run,done⟩ := duplicate_runs limit compareTime enter s old ready t root cached x input
      query atNode side hit
    exact ⟨v,run.mono (Nat.le_add_right ..) (by omega),Or.inl ⟨hit,done⟩⟩
  obtain ⟨a,locate,done,_,_⟩ := compareLeaf_runs limit compareTime s old ready t root x input query atNode side
  obtain ⟨u,set,size,marked,test,zero⟩ := mark done
  rw [decide_eq_false hit] at test
  obtain ⟨v,post,b,q',next,out⟩ := enter_runs s u old term unused input marked zero hit
  have branch := Routine.branch_runs (P:=clearFull) (Q:=enter) test next
  have all := Routine.seq_runs (p 46) locate (Routine.seq_runs (p 46) set branch)
  have pay := expense_le (c:=c) N x root
  have cap := locate.output_size
  have len := count_le (c:=c) x root
  exact ⟨v,all.mono (by unfold price work bound;omega) (by omega),Or.inr ⟨post,b,q',out⟩⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
