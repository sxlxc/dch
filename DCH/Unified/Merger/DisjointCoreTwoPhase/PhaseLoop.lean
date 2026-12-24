module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PhaseState
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch DCH.Unified.JoinDelete

namespace Phase

inductive Reach (start : State) (xs : List SiteData) : State → Queue → Prop
  | base : Reach start xs start (input xs)
  | step {s t u z p q l r w tail done tested picked sites spent k}
      (prior : Reach start xs s ⟨z::tail,done,tested,picked⟩)
      (data : SiteReady (ready s w) z p q l r w)
      (pop : Popped (ready s w) u z p q l r w)
      (out : LocalOutput (ready s w) u t z l r w (action z) sites spent)
      (go : body.Runs s t k (s.size + extraSpace z (action z))) :
      Reach start xs t (next (action z) tail done sites tested picked spent)

structure Valid (start : State) (xs : List SiteData) (limit rays picks : ℕ) : Prop where
  zero : ∀ {s b}, Reach start xs s b → saved s (arg 9) = .nil
  cap : ∀ {s b}, Reach start xs s b → s.size ≤ limit ∧ b.tested ≤ rays ∧ b.picked ≤ picks
  empty : ∀ {s done a b}, Reach start xs s ⟨[],done,a,b⟩ → s.reg (port 0) = .nil
  live : ∀ {s z tail done a b}, Reach start xs s ⟨z::tail,done,a,b⟩ →
    s.size + extraSpace z (action z) ≤ limit ∧ s.reg (port 0) = .ptr z.addr ∧
    ∃ p q l r w, s.heap.lookup z.addr = some (siteRow z p q l r w) ∧
      SiteReady (ready s w) z p q l r w

def remaining (b : Queue) (rays picks : ℕ) :=
  balance b + C_slice*(rays - b.tested) + pickPrice*(picks - b.picked)

variable {start s : State} {xs : List SiteData} {limit rays picks : ℕ} {b : Queue}

theorem loop_runs {code : Machine} (ok : Valid start xs limit rays picks)
    (advance : ∀ {s z tail done tested picked}, Reach start xs s ⟨z::tail,done,tested,picked⟩ →
      ∃ t sites spent k, code.Runs s t (k+8) limit ∧
        Reach start xs t (next (action z) tail done sites tested picked spent) ∧
        k + 11 + balance (next (action z) tail done sites tested picked spent) +
          extra_core * selections (action z) sites ≤
          balance ⟨z::tail,done,tested,picked⟩ + C_slice*spent + pickPrice * selections (action z) sites)
    (seen : Reach start xs s b) :
    ∃ t result k, (repeatWhileNeq (port 0) (slot (arg 9)) (port 27) code).Runs s t k limit ∧ Reach start xs t result ∧
      result.todo = [] ∧ t.reg (port 0) = .nil ∧
      k + balance result + extra_core * result.picked ≤
        balance b + extra_core*b.picked + C_slice*(result.tested-b.tested) +
          pickPrice*(result.picked-b.picked) + 1 ∧
      b.tested ≤ result.tested ∧ b.picked ≤ result.picked := by
  generalize hn : remaining b rays picks = n
  induction n using Nat.strong_induction_on generalizing s b with
  | h n ih =>
  have zero : s.reg (slot (arg 9)) = .nil := ok.zero seen
  obtain ⟨size,_,_⟩ := ok.cap seen
  rcases b with ⟨_|⟨z,tail⟩,done,tested,picked⟩
  · have stop := ok.empty seen
    exact ⟨s,_,1,(whileNeq_done (stop.trans zero.symm)).mono le_rfl size,seen,rfl,stop,
      by simp;omega,le_rfl,le_rfl⟩
  have ptr := (ok.live seen).2.1
  obtain ⟨t,sites,spent,k,go,reach,fee⟩ := advance seen
  have cap := ok.cap reach
  have less : remaining (next (action z) tail done sites tested picked spent) rays picks < n := by
    obtain ⟨_,a,b⟩ := cap
    rw [← hn]
    simp only [remaining,next,Nat.mul_sub,Nat.mul_add] at a b fee ⊢
    have x := Nat.mul_le_mul_left C_slice a
    have y := Nat.mul_le_mul_left pickPrice b
    rw [Nat.mul_add] at x y
    omega
  obtain ⟨v,result,j,run,last,emp,head,paid,le,ge⟩ := ih _ less reach rfl
  have ne : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by rw [ptr,zero];simp
  refine ⟨v,result,_,(whileNeq_step ne go run).mono le_rfl (by omega),last,emp,head,?_⟩
  simp only [next] at fee paid le ge ⊢
  rw [Nat.mul_add extra_core,Nat.mul_sub C_slice,Nat.mul_sub pickPrice] at paid
  rw [Nat.mul_add C_slice,Nat.mul_add pickPrice] at paid
  rw [Nat.mul_sub C_slice,Nat.mul_sub pickPrice]
  have := Nat.mul_le_mul_left C_slice le
  have := Nat.mul_le_mul_left pickPrice ge
  simp only [Nat.mul_add] at *
  omega

theorem drain_runs (ok : Valid start xs limit rays picks) (seen : Reach start xs s b) :
    ∃ t result k, drain.Runs s t k limit ∧ Reach start xs t result ∧
      result.todo = [] ∧ t.reg (port 0) = .nil ∧
      k + balance result + extra_core * result.picked ≤
        balance b + extra_core*b.picked + C_slice*(result.tested-b.tested) +
          pickPrice*(result.picked-b.picked) + 1 ∧
      b.tested ≤ result.tested ∧ b.picked ≤ result.picked := by
  apply loop_runs (code:=body) ok _ seen
  intro s z tail done tested picked seen
  obtain ⟨peak,ptr,p,q,l,r,w,row,data⟩ := ok.live seen
  obtain ⟨t,k,sites,spent,u,two,pop,out,pay⟩ := stepSiteRoutine_runs data
  have go : body.Runs s t (k+6) (s.size+extraSpace z (action z)) :=
    (Routine.seq_runs (port 27) (prepare_runs ptr row).1 two).mono (by omega)
      (max_le (Nat.le_add_right ..) le_rfl)
  have reach := Reach.step seen data pop out go
  have fee := balance_step (tail:=tail) (done:=done) (tested:=tested) (picked:=picked) out pay
  exact ⟨t,sites,spent,k,go.mono (by omega) peak,reach,fee⟩

end Phase

end DCH.Unified.Merger.DisjointCoreTwoPhase
