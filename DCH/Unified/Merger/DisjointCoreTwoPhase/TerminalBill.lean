module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalLists
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

open Phase DCH.Unified.JoinDelete

variable {s t : State} {xs : List SiteData}

theorem Phase.Reach.previous {b : Queue} (seen : Reach s xs t b)
    (blank : saved s (arg 2) = .nil) : saved t (arg 2) = .nil := by
  induction seen with
  | base => exact blank
  | step _ _ pop out _ ih =>
    rw [out.fixed _ (by decide) (by decide) (by decide),pop.bank,← ih]
    simp (disch := apply slots_ne;decide) only [ready,reg_saved,Store.put,Function.update_of_ne]

theorem Phase.FinalQueue.regular (queue : FinalQueue s xs) (blank : saved s (arg 2) = .nil) :
    Regular s xs := by
  intro u z tail done a b seen
  refine ⟨seen.previous blank,?_⟩
  intro back
  rw [((queue.state seen).1.cells z List.mem_cons_self).1]
  simp

theorem Phase.FinalQueue.drain_bill (queue : FinalQueue s xs) (zero : saved s (arg 9) = .nil)
    (blank : saved s (arg 2) = .nil) :
    ∃ t, phaseOneRoutine.Runs s t (archiveReserve xs + 179 * xs.length + 1) (s.size+1) := by
  induction xs generalizing s with
  | nil =>
    have last : s.reg (port 0) = s.reg (slot (arg 9)) := queue.head.trans zero.symm
    exact ⟨s,(whileNeq_done last).mono (by simp) (Nat.le_succ _)⟩
  | cons z xs ih =>
    obtain ⟨p,q,l,r,data⟩ := queue.ready
    have ptr : s.reg (port 0) = .ptr z.addr := queue.head
    have tag := (queue.cells z List.mem_cons_self).1
    obtain ⟨t,u,k,sites,spent,pop,out,_,go,prev,nil,pay⟩ :=
      forward_plain ptr data (by simp [tag]) blank
    rw [tag] at out go
    obtain ⟨tail,sz,rfl,_⟩ := queue.advance data pop out
    obtain ⟨v,run⟩ := ih tail nil prev
    have diff : s.reg (port 0) ≠ s.reg (slot (arg 9)) := by rw [ptr,← reg_saved,zero];simp
    have step : forwardBody.Runs s t (k+8) (s.size+1) := go
    change (repeatWhileNeq (port 0) (slot (arg 9)) (port 27) forwardBody).Runs t v _ _ at run
    have full := whileNeq_step diff step run
    refine ⟨v,full.mono ?_ ?_⟩
    · rw [stepFee,tag,show branchFee .terminal = 92 from rfl,Nat.mul_zero] at pay
      rw [List.length_cons,show archiveReserve (z::xs) = siteReserve z + archiveReserve xs from rfl]
      omega
    omega

theorem terminal_price : 9362 ≤ C_tp := by
  have h : 1000 ≤ SplitterFast.fastSplitter.C := SplitterFast.cap_min
  have b := h.trans (Nat.le_mul_of_pos_left _ rate_sp_pos)
  have lim := (MergerReplace.allowance (61 + rate_sp * SplitterFast.fastSplitter.C + I_walk)).property
  unfold C_tp Phase.pickPrice Phase.rate probeFee
  omega

end DCH.Unified.Merger.DisjointCoreTwoPhase
