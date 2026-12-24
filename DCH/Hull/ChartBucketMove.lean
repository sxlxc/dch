module

public import DCH.Hull.ChartBucketEdit
import Mathlib.Tactic

/-! On a failed containment test, adjust erases the line at its old
owner and places it at the new owner. Both descriptor pointers survive
the first call in two private registers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.BucketMemory.Native
open Merger.Physical.BridgeCode (Script ops)
open scoped Classical

abbrev MoveMem := Store (39+2) 6

def save : Script 41 6 := ops [.assignment (.copy 0 39),.assignment (.copy 1 40)]
def restore : Script 41 6 := ops [.assignment (.copy 39 0),.assignment (.copy 40 1)]
def move : Routine 41 6 :=
  .seq 38 (save.code 38) (.seq 38 ((lookupRoute .actual true).bank 2)
    (.seq 38 (restore.code 38) ((route false).bank 2)))

def moved (c : Config) (epoch : Epoch) (i v : ℕ) := placed c (removed c epoch i) i v

def moveFee (c : Config) (epoch : Epoch) (i u v : ℕ) :=
  fee true (count epoch u) + fee false (count (removed c epoch i) v) + 11

def movePeak (c : Config) (h : Rows 6) (m : Fleet) (epoch : Epoch) (i u v : ℕ) :=
  c.space h m + max (extra (count epoch u)) (extra (count (removed c epoch i) v))

variable {c : Config} {h : Rows 6} {m : Fleet} {epoch : Epoch} {i u v : ℕ}

theorem At.removed_fresh (before : At c h m epoch) (own : epoch.db.links.actual.owner i=some u) :
    (removed c epoch i).db.links.actual.owner i=none ∧ UniqueAt c.point (removed c epoch i).db i := by
  have fields : (removed c epoch i).db.links.actual.owner =
      Function.update epoch.db.links.actual.owner i none :=
    (BucketMemory.erase_ok _ _ _ before.valid before.distinct i).2.2.2.1
  refine ⟨by rw [fields,Function.update_self],?_⟩
  intro j active eq
  by_cases hit : j=i
  · exact hit
  rw [fields,Function.update_of_ne hit] at active
  exact before.distinct j i active (by simp [own]) eq

theorem move_runs (s : MoveMem) (before : At c s.heap m epoch)
    (line : c.line i) (own : epoch.db.links.actual.owner i=some u) (dest : c.active v)
    (room : ((removed c epoch i).db.heaps v).epoch.history+1≤c.exponent^4)
    (ptr : s.reg 0=.ptr (c.registry.nodes.address (.line i)))
    (target : s.reg 1=.ptr (c.registry.nodes.address (.head v))) :
    ∃t b k,Executed c s t m b move (moved c epoch i v) k (movePeak c s.heap m epoch i u v)
      (moveFee c epoch i u v) 7 := by
  let a := (s.put 39 (s.reg 0)).put 40 (s.reg 1)
  have prep := (save.sound 38 (s:=s) (t:=a) rfl).1
  obtain ⟨z,f,k,first⟩ := remove (a.base (K:=2)) before line own ptr
  let w := z.extend (a.extra (K:=2))
  have run := (lookupRoute .actual true).bank_runs (a.extra (K:=2)) first.run
  rw [Store.extend_base] at run
  have p : w.reg 39=.ptr (c.registry.nodes.address (.line i)) :=
    (Incremental.NeighborPayload.bank_high (K:=2) a z 39 (by decide)).trans ptr
  have q : w.reg 40=.ptr (c.registry.nodes.address (.head v)) :=
    (Incremental.NeighborPayload.bank_high (K:=2) a z 40 (by decide)).trans target
  let x := (w.put 0 (w.reg 39)).put 1 (w.reg 40)
  have reload := (restore.sound 38 (s:=w) (t:=x) rfl).1
  obtain ⟨fresh,unique⟩ := before.removed_fresh own
  obtain ⟨y,b,l,last⟩ := place (x.base (K:=2)) first.ready line dest fresh unique room p q
  have final_ := (route false).bank_runs (x.extra (K:=2)) last.run
  rw [Store.extend_base] at final_
  have go := Routine.seq_runs 38 prep (Routine.seq_runs 38 run (Routine.seq_runs 38 reload final_))
  have size : s.size ≤ c.space s.heap m := before.space
  have smaller : c.space z.heap f ≤ c.space s.heap m := first.space
  have middle : w.size ≤ c.space s.heap m := first.ready.space.trans smaller
  refine ⟨_,b,k+l+11,go.mono ?_ ?_,first.transition.trans last.transition,last.ready,
    last.space.trans (Nat.add_le_add_right smaller _),?_⟩
  · change 4+1+(k+1+(4+1+l)) ≤ k+l+11
    omega
  · change max s.size (max (s.size+extra (count epoch u))
        (max w.size (w.size+extra (count (removed c epoch i) v)))) ≤ _
    unfold movePeak
    omega
  · have f1 := first.paid
    have f2 := last.paid
    unfold moveFee
    omega

end DCH.Primal.Physical.ChartIndex.Buckets
