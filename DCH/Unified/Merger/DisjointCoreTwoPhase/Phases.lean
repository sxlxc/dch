module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ForwardRoute
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Fuse
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open Phase


/-- Fusion uses slots 1 and 4 for the high endpoint and the old worklist.
Restore the flags for closed and open reverse sites before the first pop. -/
def loadCandidates (side : Bool) : Step R_tp 10 := .seqList [
  .copy (port 1) (port 0),.const (Candidate.closedCode (!side)) (slot (arg 1)),.clear (slot (arg 2)),
  .clear (slot (arg 3)),.const (Candidate.openCode (!side)) (slot (arg 4)),
  .copy (slot (cell 28)) (slot (arg 7))]

def phaseTwoRoutine (side : Bool) : Machine := .seq (port 27) ((loadCandidates side).toRoutine (port 27)) drain

def candidates (side : Bool) (s : State) :=
  let u := (((s.put (port 0) (s.reg (port 1))).put (slot (arg 1)) (.scalar (Candidate.closedCode (!side)))).put
    (slot (arg 2)) .nil).put (slot (arg 3)) .nil
  (u.put (slot (arg 4)) (.scalar (Candidate.openCode (!side)))).put (slot (arg 7)) (saved s (cell 28))

theorem loadCandidates_runs (side : Bool) (s : State) :
    ((loadCandidates side).toRoutine (port 27)).Runs s (candidates side s) 15 s.size := by
  have ev : (loadCandidates side).exec s = some (candidates side s) := by
    have ne {i j : Fin R_core} (d : i.val ≠ j.val) : slot i ≠ slot j :=
      fun eq => d (Nat.add_left_cancel (congrArg Fin.val eq))
    simp (disch := first | exact apart _ _ | apply ne; decide) only [loadCandidates,
      Step.seqList,Step.exec,Option.bind_some,Store.put,Function.update_of_ne,candidates]
    rfl
  exact (Step.sound _ _ ev).1.mono (by cases side <;> decide) le_rfl

theorem Phase.rank_le (xs : List SiteData) : rank xs ≤ 5 * xs.length := by
  induction xs with
  | nil => simp [rank]
  | cons x xs ih =>
    rw [show rank (x::xs) = weight x + rank xs by rfl,List.length_cons]
    have := bounds x
    omega

variable {s : State} {xs : List SiteData} {limit rays picks : ℕ}

structure PhaseResult (s t : State) (xs : List SiteData) (b : Phase.Queue)
    (rays picks work : ℕ) : Prop where
  visited : Reach s xs t b
  empty : b.todo = []
  head : t.reg (port 0) = .nil
  tested : b.tested ≤ rays
  picked : b.picked ≤ picks
  bill : work + archiveReserve b.done + extra_core * b.picked ≤
    archiveReserve xs + rate * (5 * xs.length) + C_slice * b.tested + pickPrice * b.picked + 1

theorem phaseDrain_runs (ok : Phase.Valid s xs limit rays picks) :
    ∃ t b k, drain.Runs s t k limit ∧ PhaseResult s t xs b rays picks k := by
  obtain ⟨t,b,k,go,visited,emp,head,paid,_⟩ := drain_runs ok .base
  obtain ⟨_,tested,picked⟩ := ok.cap visited
  refine ⟨t,b,k,go,visited,emp,head,tested,picked,?_⟩
  have le := Nat.mul_le_mul_left rate (rank_le xs)
  have row : archiveReserve [] = 0 := rfl
  have none : rank [] = 0 := rfl
  simp only [balance,emp,input,row,none,Nat.mul_zero,Nat.sub_zero] at paid
  omega

/-- The joined and mixed tape interfaces represent ordinary cells. Their
specialized drain uses the same dispatch until an inversion is encountered. -/
def Phase.Regular (s : State) (xs : List SiteData) :=
  ∀ {u z tail done a b}, Reach s xs u ⟨z::tail,done,a,b⟩ →
    saved u (arg 2) = .nil ∧ ∀ back, Dispatch.action z ≠ .walk back

theorem phaseOneRoutine_runs_regular (ok : Phase.Valid s xs limit rays picks) (regular : Regular s xs) :
    ∃ t b k, phaseOneRoutine.Runs s t k limit ∧ PhaseResult s t xs b rays picks k := by
  have advance : ∀ {u z tail done a b}, Reach s xs u ⟨z::tail,done,a,b⟩ →
      ∃ t sites spent k, forwardBody.Runs u t (k+8) limit ∧
        Reach s xs t (next (Dispatch.action z) tail done sites a b spent) ∧
        k + 11 + balance (next (Dispatch.action z) tail done sites a b spent) +
          extra_core * selections (Dispatch.action z) sites ≤
          balance ⟨z::tail,done,a,b⟩ + C_slice*spent + pickPrice * selections (Dispatch.action z) sites := by
    intro u z tail done a b seen
    obtain ⟨peak,ptr,p,q,l,r,w,_,data⟩ := ok.live seen
    obtain ⟨blank,no⟩ := regular seen
    obtain ⟨t,v,k,sites,spent,pop,out,one,two,_,_,pay⟩ := forward_plain ptr data no blank
    exact ⟨t,sites,spent,k,two.mono le_rfl peak,.step seen data pop out one,balance_step out pay⟩
  obtain ⟨t,b,k,go,visited,emp,head,paid,_⟩ := loop_runs ok advance .base
  obtain ⟨_,tested,picked⟩ := ok.cap visited
  refine ⟨t,b,k,go,visited,emp,head,tested,picked,?_⟩
  have le := Nat.mul_le_mul_left rate (rank_le xs)
  have row : archiveReserve [] = 0 := rfl
  have none : rank [] = 0 := rfl
  simp only [balance,emp,input,row,none,Nat.mul_zero,Nat.sub_zero] at paid
  omega

theorem phaseTwoRoutine_runs {side : Bool} (ok : Phase.Valid (candidates side s) xs limit rays picks) :
    ∃ t b k, (phaseTwoRoutine side).Runs s t (k+16) limit ∧
      PhaseResult (candidates side s) t xs b rays picks k := by
  obtain ⟨t,b,k,go,post⟩ := phaseDrain_runs ok
  have sz : s.size ≤ limit := (ok.cap .base).1
  exact ⟨_,_,_,(Routine.seq_runs (port 27) (loadCandidates_runs side s) go).mono
    (by omega) (max_le sz le_rfl),post⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
