module

public import DCH.Hull.ChartBucketRenewPair
import Mathlib.Tactic

/-! On a positive-height directory, batches whose endpoints are
already present preserve the physical tree. Each occurrence still
executes the comparison and reserves a name in the symbolic clock. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Leaf Report endpoints)
open BucketMemory.Native.Historical (Preserves SideAt)
open Merger.Physical.BridgeCode (Script Atom ops)
open Seek Seek.Up
open scoped Classical


def Matches (c : Config) (k : ℕ) (t : Sentinels.Symbolic.Tree (k+1)) (rs : List Report) :=
  ∀x∈endpoints rs,order c x (k+1) t=.eq

def keys (c : Config) (idx : Epoch) (rs : List Report) :=
  Sentinels.Symbolic.keys baseHeap.toVerticalHeap c.point (Sentinels.Symbolic.powers c.tag)
    (degree c.exponent) idx (endpoints rs)
def next (idx : Epoch) := First.reserve (First.reserve idx)

variable {c : Config} {idx : Epoch} {fb : Row} {q h : Rows 6} {k : ℕ}
    {t : Sentinels.Symbolic.Tree (k+1)} {m : Fleet} {side : Word} {rs : List Report} {r : Report}

theorem Matches.cons (ok : Matches c k t (r::rs)) :
    order c r.lo (k+1) t=.eq ∧ order c r.hi (k+1) t=.eq ∧ Matches c k t rs := by
  change ∀x∈r.lo::r.hi::endpoints rs,_ at ok
  exact ⟨ok _ List.mem_cons_self,ok _ (.tail _ List.mem_cons_self),fun x mem => ok x (.tail _ (.tail _ mem))⟩

theorem next_eq (root : idx.tree.root=.live (k+1) t) (cached : Cached idx.tree.extents (k+1) t)
    (ok : Matches c k t (r::rs)) :
    Stream.inserted c idx (r::rs)=Stream.inserted c (next idx) rs ∧
      (keys c idx (r::rs)).time=keyTime c idx r.lo+
        (keyTime c (First.reserve idx) r.hi+(keys c (next idx) rs).time+1)+1 := by
  have low_ := inserted_hit root cached ok.cons.1
  have high_ := inserted_hit (epoch:=First.reserve idx) root cached ok.cons.2.1
  change Stream.inserted c (Split.inserted c (Split.inserted c idx r.lo) r.hi) rs=_ ∧
    keyTime c idx r.lo+(keyTime c (Split.inserted c idx r.lo) r.hi+
      (keys c (Split.inserted c (Split.inserted c idx r.lo) r.hi) rs).time+1)+1=_
  rw [low_,high_];exact ⟨rfl,rfl⟩

/-- No root or endpoint cache is read when the new report stack is empty. -/
def Available (c : Config) (idx : Epoch) (rs : List Report) :=
  rs=[] ∨ ∃k t,idx.tree.root=.live (k+1) t ∧ Cached idx.tree.extents (k+1) t ∧ Matches c k t rs

theorem next_state (old : Archive c h m idx q fb) (ready : Stream.Stable c h m idx fb side)
    (ok : Available c idx rs) :
    Archive c h m (Stream.inserted c idx rs) q fb ∧
      Stream.Stable c h m (Stream.inserted c idx rs) fb side ∧
      c.potential m (Stream.inserted c idx rs)=c.potential m idx := by
  induction rs generalizing idx with
  | nil => exact ⟨old,ready,rfl⟩
  | cons r rs ih =>
    obtain ⟨k,t,root,cached,ok⟩ := ok.resolve_left (by simp)
    rw [(next_eq root cached ok).1]
    obtain ⟨a,b,p⟩ := ih (idx:=next idx) (First.reserve_ok (First.reserve_ok old))
      (stable_reserve (stable_reserve ready)) (.inr ⟨k,t,root,cached,ok.cons.2.2⟩)
    exact ⟨a,b,p⟩

def rate (N M : ℕ) := Seek.factor N+Seek.base+M+40
def work (N M : ℕ) (c : Config) (idx : Epoch) (rs : List Report) :=
  rate N M*(keys c idx rs).time
def peak (c : Config) (idx : Epoch) (rs : List Report) := 1+(keys c idx rs).time

theorem step_charge (N M : ℕ) (root : idx.tree.root=.live (k+1) t)
    (cached : Cached idx.tree.extents (k+1) t) (ok : Matches c k t (r::rs)) :
    pairStep N M c idx r+10+work N M c (next idx) rs≤work N M c idx (r::rs) ∧
    1+max (Seek.count c r.lo (k+1) t) (Seek.count c r.hi (k+1) t)≤peak c idx (r::rs) ∧
    peak c (next idx) rs≤peak c idx (r::rs) := by
  have a := count_le (c:=c) r.lo root
  have b := count_le (c:=c) (epoch:=First.reserve idx) r.hi root
  unfold work peak pairStep keyStep hitCharge
  rw [(next_eq root cached ok).2]
  have lo := Nat.mul_le_mul_right (keyTime c idx r.lo) (show Seek.factor N≤rate N M by unfold rate;omega)
  have hi := Nat.mul_le_mul_right (keyTime c (First.reserve idx) r.hi) (show Seek.factor N≤rate N M by unfold rate;omega)
  have cap : Seek.base+M+40≤rate N M := by unfold rate;omega
  simp only [Nat.mul_add,Nat.mul_one]
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.Renew
