module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Enqueue
public import DCH.Machine.PeakByTime
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item Step)
open FingerTree24SplitJoin (Rep)
open Splitter (Packet firstPtr values)
open SplitterIO (Entries)
namespace Fusion

variable {s : Splitter.Mem} {xs ys : Entries} {p q : ℕ} {a b g f : Heap} {mid : List Item}

structure Pair (s : Splitter.Mem) (xs ys : Entries) (p q : ℕ) (a b g f : Heap)
    (mid : List Item) : Prop where
  left : Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p a
  right : Rep (s.reg 7) (s.reg 8) (s.reg 9) ys q b
  pkt : Packet f mid g
  ptr : s.reg 31 = firstPtr mid
  part : Split s.heap (a ∪ b) g
  sep : a.Disjoint b
  ord : ((xs ++ values mid ++ ys).map Prod.fst).Pairwise (· < ·)

/-- The join only tests vacancy and saves a header. Its actual peak
is independent of the sizes of the two input trees. -/
theorem short (r : Pair s xs ys p q a b g f mid) :
    ∃ t, fastSplitter.join.Runs s t 42 (s.size+42) := by
  let u := SplitterFast.vacantState s
  have start := SplitterFast.vacancy_runs s
  by_cases e : u.reg 30 = u.reg 27
  · have br : (Comparison.equal 30 27).target u = some true := by simp [Comparison.target,e]
    exact ⟨u,((Routine.seq_runs 27 start (Routine.branch_runs (Q:=SplitterFast.joinCode)
      br (Routine.skip_runs u))).mono (by decide) le_rfl).peak_by_time⟩
  have br : (Comparison.equal 30 27).target u = some false := by simp [Comparison.target,e]
  obtain ⟨t,_,run,_⟩ := SplitterFast.join_base u xs ys mid a b g f p q
    (by simpa +decide [u,SplitterFast.vacantState,Store.put] using r.left)
    (by simpa +decide [u,SplitterFast.vacantState,Store.put] using r.right)
    r.pkt (by simp +decide [u,SplitterFast.vacantState,Store.put,r.ptr]) r.part.eq r.sep
    r.part.sep r.ord
  exact ⟨t,(Routine.seq_runs 27 start (Routine.branch_runs (P:=.skip 32 10) br run)).peak_by_time⟩

def joinRoutine := embed fastSplitter.join
def joinRate := (MergerReplace.allowance (rate_sp * fastSplitter.C + I_walk)).val

private theorem join_paid {k z n rate c cost m l cap : ℕ}
    (room : rate*c + cost ≤ cap) (pos : 1 ≤ rate) (h : k + z ≤ p + q + c*(1+n)) :
    k + (rate*z + cost*(l+n+m)) ≤ (rate*p+cost*l) + (rate*q+cost*m) + cap*(1+n) := by
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right (1+n) room) _)
  have fee := Nat.mul_le_mul_left rate h
  have le := Nat.mul_le_mul_right k pos
  rw [Nat.one_mul] at le
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,← Nat.mul_assoc] at fee
  rw [Nat.add_mul,Nat.mul_add cost,Nat.mul_add cost,Nat.mul_add cost]
  omega

private theorem tighten {P : Splitter.Code} {t : Splitter.Mem} {k peak : ℕ}
    (run : P.Runs s t k peak) (bound : ∃ v, P.Runs s v 42 (s.size+42)) :
    P.Runs s t k (s.size+42) := by
  by_cases le : k ≤ 42
  · exact run.peak_by_time.mono le_rfl (by omega)
  obtain ⟨v,call⟩ := bound
  obtain ⟨_,hu,x,_⟩ := run.call
  obtain ⟨_,hv,y,_⟩ := call.call
  have e := hu.symm.trans ((congrArg P.memory (x.unique y).1).trans hv)
  rw [e];exact call.mono (by omega) le_rfl

theorem joinRoutine_runs {s : State} (r : Pair (low s) xs ys p q a b g f mid) :
    ∃ t z h w, joinRoutine.Runs s t w (s.size+42) ∧ saved t = saved s ∧
      Split t.heap h f ∧ fastSplitter.closed (t.reg (port 0)) _
        (SplitterIO.joined xs (values mid) ys) z h ∧
      w + (rate_sp*z + I_walk*(xs ++ values mid ++ ys).length) ≤
        walkReserve xs p + walkReserve ys q + joinRate*(1+mid.length) := by
  obtain ⟨u,z,h,k,run,heap,sep,tree,paid⟩ := fastSplitter.join_runs (low s) xs ys mid a b g f p q
    r.left r.right r.pkt r.ptr r.part.eq r.sep r.part.sep r.ord
  have go := tighten run (short r)
  obtain ⟨t,call,out,keep⟩ := embed_runs go
  refine ⟨t,z,h,k,call,keep,⟨(congrArg Store.heap out).trans heap,sep⟩,?_,?_⟩
  · change fastSplitter.closed ((low t).reg 0) _ _ _ _
    rw [out];exact tree
  rw [List.length_append,List.length_append,show (values mid).length = mid.length from List.length_map _]
  exact join_paid (MergerReplace.allowance _).property rate_sp_pos paid

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
