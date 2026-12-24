module

public import DCH.Hull.ChartBucketSeekCost
public import DCH.Parametric.BucketCompare
import Mathlib.Tactic

/-! The leaf decision follows the very path produced by the resident
descent. Its two key pointers come directly from that descent. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open HierarchySeekMachine (descent)
open BucketMemory.Native.Historical (Preserves SideAt)

open scoped Classical

abbrev Full := NavigationRoute.Mem
abbrev FullProg := Routine (PageKeyMachine.Width+47) 6

def ports : Fin (width+4) ↪ Fin (PageKeyMachine.Width+47) :=
  ⟨fun j => ⟨j.val,by unfold width at *;omega⟩,by intro i j e; have h := congrArg Fin.val e;exact Fin.ext h⟩

def compareLeaf : FullProg := .seq (NavigationRoute.port 46) (RegisterMap.program program ports)
  (BucketMemory.Native.Historical.compare 22 19 2)

def order (c : Config) (x : Leaf) (k : ℕ) (t : Sentinels.Symbolic.Tree k) :=
  (test (.key (Key.named c.tag x)) (.key (descent (Key.named c.tag x) k (tree c k t) []).1.2)).ret

def price (N M : ℕ) (c : Config) (x : Leaf) (k : ℕ) (t : Sentinels.Symbolic.Tree k) :=
  expense N c x k t+1+(M+7)

structure Decided (c : Config) (fb : Row) (k : ℕ) (t : Sentinels.Symbolic.Tree (k+1))
    (x : Leaf) (i : ℕ) (s v : Full) : Prop where
  sign : v.reg (NavigationRoute.port 2)=.scalar (Perturb.Sparse.Physical.encode (order c x (k+1) t))
  trace : ∃u,Reached c fb k t x i (RegisterMap.gather ports s) u ∧ v.heap=u.heap ∧
    (∀j : Fin 32,j≠2 → v.reg (ports (pin j))=u.reg (pin j)) ∧
    v.reg (ports phead)=u.reg phead ∧ v.reg (ports null_)=u.reg null_

variable {c : Config} {q : Rows 6} {epoch : Epoch} {k : ℕ} {fb : Row}
    {m : Fleet} {i N M : ℕ} {w : Word}

theorem compareLeaf_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Full) (old : Archive c s.heap m epoch q fb) (ready : Stream.Stable c s.heap m epoch fb w)
    (t : Sentinels.Symbolic.Tree (k+1)) (root : epoch.tree.root=.live (k+1) t)
    (x : Leaf) (input : SideAt fb c.tag q i (.key (Key.named c.tag x)))
    (query : s.reg (NavigationRoute.port 22)=.ptr i) (atNode : s.reg (NavigationRoute.port 20)=c.root)
    (side : s.reg (NavigationRoute.port 21)=w) :
    ∃v,compareLeaf.Runs s v (price N M c x (k+1) t) (s.size+1+count c x (k+1) t) ∧
      Decided c fb k t x i s v ∧ Archive c v.heap m epoch q fb ∧
      Stream.Stable c v.heap m epoch fb w := by
  let a := RegisterMap.gather ports s
  obtain ⟨u,found,done,now_,stable⟩ := run limit a old ready t root x input query atNode side
  let b := RegisterMap.store ports s.reg u
  have first : (RegisterMap.program program ports).Runs s b (expense N c x (k+1) t)
      (s.size+1+count c x (k+1) t) := by
    have h := RegisterMap.runs program ports s.reg found
    unfold a at h;rw [RegisterMap.store_gather] at h;exact h
  have inside (j) : b.reg (ports j)=u.reg j := RegisterMap.inside ports s.reg u.reg j
  obtain ⟨_,_,_,_,path⟩ := done.path
  have arg : b.reg (NavigationRoute.port 22)=.ptr i := (inside (pin 22)).trans path.query
  obtain ⟨v,second,heap,sign,keep⟩ := BucketMemory.Native.Historical.compare_runs b 22 19 2
    old.fallback input.2 path.key.2 (input.mono now_.reads).1 path.key.1 arg
    ((inside (pin 19)).trans path.leaf)
  rw [compareTime] at second
  rw [show b.heap=u.heap from rfl] at heap
  have both := Routine.seq_runs (NavigationRoute.port 46) first second
  refine ⟨v,both.mono (by unfold price;omega) (max_le le_rfl first.output_size),
    ⟨sign,u,done,heap,?_,(keep 32 (by decide)).trans (inside phead),
      (keep 35 (by decide)).trans (inside null_)⟩,by rw [heap];exact now_,by rw [heap];exact stable⟩
  intro j ne
  have neq : Fin.castAdd 15 j≠2 := by intro h;have e := congrArg Fin.val h;exact ne (Fin.ext e)
  exact (keep _ neq).trans (inside (pin j))

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
