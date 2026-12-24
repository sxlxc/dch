module

public import DCH.Hull.ChartBucketSeekClear
public import DCH.Hull.ChartBucketSeekHit
public import DCH.Hull.ChartBucketFirstKeys
import Mathlib.Tactic

/-! Dispatch by the sign returned by the physical leaf comparison.
The equality branch completes insertion on a positive-height hierarchy,
returns the old storage and accounts for every temporary allocation. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf powers)
open BucketMemory.Native.Historical (Preserves SideAt)
open scoped Classical
local notation "p" => NavigationRoute.port

def testZero := Assignment.constant 0 (p 46)
def equal := Comparison.equal (p 2) (p 46)
def dispatch (miss : FullProg) : FullProg := .seq (p 46) compareLeaf
  (.seq (p 46) (testZero.routine 6) (.branch equal clearFull miss))

variable {c : Config} {q : Rows 6} {epoch : Epoch} {k : ℕ} {fb : Row}
    {m : Fleet} {i N M : ℕ} {w : Word} {x : Leaf}

theorem mark {s v : Full} {t : Sentinels.Symbolic.Tree (k+1)}
    (done : Decided c fb k t x i s v) :
    ∃u,(testZero.routine 6).Runs v u 1 v.size ∧ u.size=v.size ∧
      Decided c fb k t x i s u ∧ equal.target u=some (decide (order c x (k+1) t=.eq)) ∧ u.reg (p 46)=.scalar 0 := by
  let u := v.put (p 46) (.scalar 0)
  have low (j : Fin (width+4)) : u.reg (ports j)=v.reg (ports j) := by
    have ne : ports j ≠ p 46 := by
      intro e
      have val := congrArg Fin.val e
      change j.val=PageKeyMachine.Width+46 at val
      have lt : j.val<PageKeyMachine.Width+32+4 := j.isLt
      omega
    simp [u,Store.put,ne]
  have sign : u.reg (p 2)=v.reg (p 2) := by simp [u,Store.put]
  refine ⟨u,Assignment.runs rfl,rfl,⟨sign.trans done.sign,?_⟩,?_,by simp [u,Store.put]⟩
  · obtain ⟨a,path,heap,reg,head,zero⟩ := done.trace
    exact ⟨a,path,heap,fun j ne => (low _).trans (reg j ne),(low _).trans head,(low _).trans zero⟩
  · have zero : u.reg (p 46)=.scalar 0 := by simp [u,Store.put]
    simp only [equal,Comparison.target,sign,done.sign,zero]
    cases order c x (k+1) t <;> norm_num [Perturb.Sparse.Physical.encode]

theorem inserted_hit {t : Sentinels.Symbolic.Tree k} (root : epoch.tree.root=.live k t)
    (cached : Cached epoch.tree.extents k t) (hit : order c x k t=.eq) :
    Split.inserted c epoch x=First.reserve epoch := by
  obtain ⟨batch,writes⟩ := hit_log cached hit (degree c.exponent) epoch.tree.fresh (epoch.tree.fresh+1)
  simp only [Split.inserted,Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,
    root,batch,writes,Sentinels.Symbolic.splits]
  exact congrArg (fun r => ({epoch with tree := {epoch.tree with root := r, fresh := epoch.tree.fresh+1}} : Epoch)) root.symm

def bound (N M : ℕ) (c : Config) (epoch : Epoch) (x : Leaf) :=
  factor N*keyTime c epoch x+base+M+13

theorem duplicate_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (miss : FullProg) (s : Full) (old : Archive c s.heap m epoch q fb)
    (ready : Stream.Stable c s.heap m epoch fb w) (t : Sentinels.Symbolic.Tree (k+1))
    (root : epoch.tree.root=.live (k+1) t) (cached : Cached epoch.tree.extents (k+1) t)
    (x : Leaf) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (p 22)=.ptr i) (atNode : s.reg (p 20)=c.root)
    (side : s.reg (p 21)=w) (hit : order c x (k+1) t=.eq) :
    ∃v,(dispatch miss).Runs s v (bound N M c epoch x) (s.size+1+keyTime c epoch x) ∧
      v.heap=s.heap ∧ Archive c v.heap m (Split.inserted c epoch x) q fb ∧
      Stream.Stable c v.heap m (Split.inserted c epoch x) fb w ∧
      c.potential m (Split.inserted c epoch x)=c.potential m epoch := by
  obtain ⟨a,locate,done,_,_⟩ := compareLeaf_runs limit compareTime s old ready t root x input query atNode side
  obtain ⟨u,set,size,marked,test,_⟩ := mark done
  rw [hit,decide_eq_true_eq.mpr rfl] at test
  obtain ⟨v,release,heap⟩ := clearFull_runs marked
  have branch := Routine.branch_runs (P:=clearFull) (Q:=miss) test release
  have all := Routine.seq_runs (p 46) locate (Routine.seq_runs (p 46) set branch)
  have pay := expense_le (c:=c) N x root
  have cap := locate.output_size
  have len := count_le (c:=c) x root
  refine ⟨v,all.mono (by unfold price bound;omega) (by omega),heap,?_⟩
  rw [heap,inserted_hit root cached hit]
  obtain ⟨d,a,keep,away⟩ := ready.footprint
  exact ⟨First.reserve_ok old,⟨d,⟨a.hierarchy,a.links⟩,keep,away⟩,rfl⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
