module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Meter
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (repeatWhileNeq)

namespace Phase

def prepare : Step R_tp 10 := .seqList [
  .copy (port 0) (slot anchor),.read (port 0) 9 (slot (arg 8)),.clear (slot (arg 9))]

def ready (s : State) (w : Word) :=
  ((s.put (slot anchor) (s.reg (port 0))).put (slot (arg 8)) w).put (slot (arg 9)) .nil

def body : Machine := .seq (port 27) (prepare.toRoutine (port 27)) stepSiteRoutine

def drain : Machine := repeatWhileNeq (port 0) (slot (arg 9)) (port 27) body

variable {s : State} {z : SiteData} {p q l r w : Word}

theorem prepare_runs (cur : s.reg (port 0) = .ptr z.addr)
    (row : s.heap.lookup z.addr = some (siteRow z p q l r w)) :
    (prepare.toRoutine (port 27)).Runs s (ready s w) 5 s.size ∧
    saved (ready s w) anchor = .ptr z.addr ∧ saved (ready s w) (arg 8) = w ∧
    saved (ready s w) (arg 9) = .nil ∧ (low (ready s w)).reg 0 = .ptr z.addr := by
  have diff {i j : Fin R_core} (d : i ≠ j) : slot i ≠ slot j :=
    fun e => d (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))
  have sep (i j) : port i ≠ slot j := (apart j i).symm
  have ev : prepare.exec s = some (ready s w) := by
    simp [prepare,Step.seqList,Step.exec,ready,Store.put,sep,cur,row];rfl
  refine ⟨(Step.sound _ _ ev).1,?_⟩
  change (ready s w).reg (slot anchor) = _ ∧ (ready s w).reg (slot (arg 8)) = _ ∧
    (ready s w).reg (slot (arg 9)) = _ ∧ (ready s w).reg (port 0) = _
  simp [ready,Store.put,sep,cur,diff (by decide : arg 8 ≠ arg 9),
    diff (by decide : anchor ≠ arg 9),diff (by decide : anchor ≠ arg 8)]

structure Queue where
  todo : List SiteData
  done : List SiteData
  tested : ℕ
  picked : ℕ

def next (a : Action) (tail done sites : List SiteData) (tested picked spent : ℕ) : Queue :=
  ⟨pending a sites ++ tail,stored a sites ++ done,tested + spent,picked + selections a sites⟩

def balance (b : Queue) :=
  archiveReserve b.todo + archiveReserve b.done + rate * rank b.todo

def pickPrice := rate * 10 + extra_core

def input (xs : List SiteData) : Queue := ⟨xs,[],0,0⟩

theorem balance_step {u t : State} {sites tail done : List SiteData}
    {spent tested picked k : ℕ}
    (out : LocalOutput (ready s w) u t z l r w (action z) sites spent)
    (fee : k + archiveReserve sites ≤ siteReserve z +
      C_slice*spent + stepFee z) :
    let b := next (action z) tail done sites tested picked spent
    k + 11 + balance b + extra_core * selections (action z) sites ≤
      balance ⟨z::tail,done,tested,picked⟩ + C_slice*spent +
      pickPrice * selections (action z) sites := by
  have change_ := progress out
  have parts : archiveReserve (pending (action z) sites) + archiveReserve (stored (action z) sites) =
      archiveReserve sites := by
    unfold pending stored;split <;> simp [archiveReserve]
  have add (a b : List SiteData) : rank (a ++ b) = rank a + rank b := by simp [rank]
  have cons : archiveReserve (z::tail) = siteReserve z + archiveReserve tail := rfl
  have count : rank (z::tail) = weight z + rank tail := rfl
  simp only [balance,next,archive_append,add,cons,count,Nat.mul_add,pickPrice,Nat.add_mul,
    Nat.mul_assoc]
  unfold stepFee at fee
  omega

end Phase

end DCH.Unified.Merger.DisjointCoreTwoPhase
