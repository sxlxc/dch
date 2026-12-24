module

public import DCH.Hull.ChartBucketSeekFits
import Mathlib.Tactic

/-! The same native control flow reaches either the one-page or
two-page result. The receipt states the exact symbolic batch and
the executed branch's work and peak space. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf powers)
open scoped Classical

def repair := Routine.branch check Split.Log.overflow fit
def upward := Routine.seq 62 start repair
def parent (epoch : Epoch) : List Record → ℕ
  | [] => epoch.tree.fresh
  | f::_ => f.tree.1

def batch (c : Config) (epoch : Epoch) (x : Leaf) (z : Parent) (j : ℕ) :=
  (Sentinels.Symbolic.growWrites (powers c.tag) (degree c.exponent) x j (epoch.tree.fresh+1) 1 z).ret.batch

def Repaired (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (z : Parent) (o : Ordering)
    (a : Layout) (r : Splice) (j : ℕ) (u v : Split.Log.Mem) (time space : ℕ) :=
  let es := entries c epoch x z o
  let g := degree c.exponent
  (∃l,fixed c epoch x z o=.one l ∧ batch c epoch x z j=⟨.one (z.1,l),[],epoch.tree.fresh+2⟩ ∧
    Repacked c post epoch fb z a r l u v ∧
    time=fitTime a r es (namedSide c l)+1 ∧ space=max u.size (fitSpace u.size a es (namedSide c l))) ∨
  (∃l h,fixed c epoch x z o=.two l h ∧ batch c epoch x z j=⟨.two (z.1,l) (epoch.tree.fresh+2,h),[event epoch z j l h],epoch.tree.fresh+3⟩ ∧
    Overflow c post epoch fb z a r j l h u v ∧
    time=splitTime a r g es (namedSide c l) (namedSide c h)+1 ∧
    space=max u.size (splitSpace u.size g es (namedSide c l) (namedSide c h)))

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u : Split.Log.Mem} {fs : List Record}

theorem repair_runs {src} (p : Prepared c post epoch fb x z o a r u)
    (top : Popped (Locate.addr c) src u (degree c.exponent) (call c x z) fs)
    (positive : 0<degree c.exponent) (tag : post.tag=c.tag) (cached : Cached epoch.tree.extents 1 z)
    (earlier : z.1<epoch.tree.fresh) (zero : u.reg 57=.nil)
    (dec : order c x 1 z=o) (miss : o≠.eq) :
    ∃v time space,repair.Runs u v time space ∧ Repaired c post epoch fb x z o a r (parent epoch fs) u v time space := by
  have test : check.target u=some (decide (2*degree c.exponent≤z.2.arity)) := top.full
  have actual : batch c epoch x z (parent epoch fs)=_ := local_batch (epoch:=epoch) (parent epoch fs) dec miss
  by_cases full : 2*degree c.exponent≤z.2.arity
  · rw [decide_eq_true full] at test
    obtain ⟨v,l,h,split_,run,done⟩ := overflow_runs p top full positive (parent epoch fs) tag cached earlier zero
    rw [split_] at actual
    exact ⟨v,_,_,Routine.branch_runs (P:=Split.Log.overflow) (Q:=fit) test run,Or.inr ⟨l,h,split_,actual,done,rfl,rfl⟩⟩
  · rw [decide_eq_false full] at test
    obtain ⟨v,l,eq,run,done⟩ := fit_runs p top (Nat.lt_of_not_ge full) cached
    rw [eq] at actual
    exact ⟨v,_,_,Routine.branch_runs (P:=Split.Log.overflow) (Q:=fit) test run,Or.inl ⟨l,eq,actual,done,rfl,rfl⟩⟩

variable {s v : Full} {q q' : Rows 6} {m b : Fleet} {i k : ℕ} {t : Sentinels.Symbolic.Tree (k+1)}

structure Ascended (c post : Config) (epoch : Epoch) (fb : Row) (x : Leaf) (k : ℕ)
    (t : Sentinels.Symbolic.Tree (k+1)) (src dst : Split.Log.Mem) (time space : ℕ) : Prop where
  first : ∃u a r fs work peak,
    Returned c x k t src u ∧ Prepared c post epoch fb x (bottom c x k t) (order c x (k+1) t) a r u ∧
    frames c x (k+1) t=call c x (bottom c x k t)::fs ∧
    Repaired c post epoch fb x (bottom c x k t) (order c x (k+1) t) a r (parent epoch fs) u dst work peak ∧
    time=27+work+1 ∧ space=max src.size peak

theorem upward_runs (entry : Entered c epoch fb q m k t x i s v post b q')
    (degree_ : s.reg (NavigationRoute.port 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (root : epoch.tree.root=.live (k+1) t) (cached : Cached epoch.tree.extents (k+1) t)
    {source : Rows 6} (prior_ : BucketMemory.Native.Historical.Preserves source q)
    (input : BucketMemory.Native.Historical.SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (editable : Editable c s.heap source fb k t) (unused : ¬c.active (epoch.tree.fresh+1))
    (logical : Packet.Current c epoch) (positive : 0<degree c.exponent) (extra : Fin 16→Word) :
    ∃w time space,upward.Runs (take v extra) w time space ∧
      Ascended c post epoch fb x k t (take v extra) w time space := by
  obtain ⟨u,pop_,back⟩ := start_runs entry degree_ extra
  obtain ⟨a,old⟩ := table editable x
  obtain ⟨r,prep⟩ := assemble entry back unused prior_ input old
  obtain ⟨fs,stack,top⟩ := back.stack
  obtain ⟨mem,bottom_⟩ := bottom_valid (c:=c) x cached
  have earlier := older_node logical (bottom c x k t).1 (by rw [root];exact mem)
  have tag : post.tag=c.tag := entry.continuation.tag
  have dec : order c x 1 (bottom c x k t)=order c x (k+1) t := by
    rw [order_aim c x 1,order_aim c x (k+1),back.focus];rfl
  obtain ⟨w,time,space,repair_,done⟩ := repair_runs prep top positive tag bottom_ earlier back.log dec entry.lessOrGreater
  exact ⟨w,_,_,Routine.seq_runs 62 pop_ repair_,⟨u,a,r,fs,time,space,back,prep,stack,done,by omega,rfl⟩⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up
