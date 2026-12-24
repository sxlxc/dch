module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
namespace Dispatch

def pop : Splitter.Micro := .seqList [
  .read 0 9 1,.read 0 2 2,.read 0 3 3,.read 2 0 4,.read 3 0 5,
  .read 0 6 6,.read 0 4 7,.const Kind.awaiting.code 8,.const Kind.inverted.code 9,
  .clear 10,.write 0 9 10]

def readState (s : Splitter.Mem) (z : SiteData) (w : Word) :=
  let u := ((s.put 1 w).put 2 (.ptr z.lo.addr)).put 3 (.ptr z.hi.addr)
  let v := (((u.put 4 (.scalar z.lo.kind.code)).put 5 (.scalar z.hi.kind.code)).put 6
    z.flags).put 7 z.handle
  ((v.put 8 (.scalar Kind.awaiting.code)).put 9 (.scalar Kind.inverted.code)).put 10 .nil

variable {s : Splitter.Mem} {z : SiteData} {p q l r w a b : Word}

theorem pop_runs (pos : s.reg 0 = .ptr z.addr)
    (site : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (lo : s.heap.lookup z.lo.addr = some (boundRow z.lo a))
    (hi : s.heap.lookup z.hi.addr = some (boundRow z.hi b)) :
    (pop.toRoutine 27).Runs s
      ⟨(readState s z w).reg,s.heap.insert z.addr (siteRow z p q l r)⟩ 21 s.size := by
  have left : siteRow z p q l r w 2 = .ptr z.lo.addr := rfl
  have right : siteRow z p q l r w 3 = .ptr z.hi.addr := rfl
  have row : Function.update (siteRow z p q l r w) 9 .nil = siteRow z p q l r := by
    funext j;fin_cases j <;> rfl
  refine (Step.sound pop 27 ?_).1
  simp +decide [pop,Step.seqList,Step.exec,Store.put,readState,pos,site,lo,hi,left,right,row]
  rfl

inductive Action
  | ray (back : Bool)
  | terminal
  | probe (closed : Bool)
  | walk (back : Bool)
  | reopen
  deriving DecidableEq

def Action.tag : Action → ℝ
  | .ray false => 0
  | .ray true => 1
  | .terminal => 2
  | .probe false => 3
  | .probe true => 4
  | .walk false => 5
  | .walk true => 6
  | .reopen => 7

def choose (lo hi handle : Word) (closed : Bool) : Action :=
  if lo = .scalar Kind.inverted.code then if closed then .reopen else .walk false
  else if hi = .scalar Kind.inverted.code then if closed then .reopen else .walk true
  else if lo = .scalar Kind.awaiting.code then .ray false
  else if hi = .scalar Kind.awaiting.code then .ray true
  else if handle = .nil then .terminal
  else .probe closed

def action (z : SiteData) :=
  choose (.scalar z.lo.kind.code) (.scalar z.hi.kind.code) z.handle z.closed

def modes : List ℝ := [2,3,6,7,10,11,14,15]
def closedBit (flags : Word) (xs : List ℝ) := xs.any fun n => decide (flags = .scalar n)

theorem closedBit_flags (z : SiteData) : closedBit z.flags modes = z.closed := by
  unfold SiteData.flags
  generalize z.closed = c
  generalize z.polarity = p
  generalize z.leftUsed = l
  generalize z.rightUsed = r
  cases c <;> cases p <;> cases l <;> cases r <;> norm_num [closedBit,modes,Bool.toNat]

def decode : List ℝ → Splitter.Micro
  | [] => .clear 11
  | n::ns => .seq (.const n 12) (.ifEq 6 12 (.copy 8 11) (decode ns))

theorem decode_exec (xs : List ℝ) (s : Splitter.Mem) :
    ∃ t, (decode xs).exec s = some t ∧ t.heap = s.heap ∧
      t.reg 11 = (if closedBit (s.reg 6) xs then s.reg 8 else .nil) ∧
      ∀ i : Fin 32, i ≠ 11 → i ≠ 12 → t.reg i = s.reg i := by
  induction xs generalizing s with
  | nil =>
    exact ⟨_,rfl,rfl,rfl,fun _ d _ => Function.update_of_ne d ..⟩
  | cons n ns ih =>
    let u := s.put 12 (.scalar n)
    by_cases test : s.reg 6 = .scalar n
    · refine ⟨u.put 11 (u.reg 8),?_,rfl,?_,?_⟩
      · simp +decide [decode,Step.exec,u,Store.put,test]
      · simp +decide [closedBit,u,Store.put,test]
      intro i a b
      simp [u,Store.put,a,b]
    obtain ⟨t,ev,heap,bit,keep⟩ := ih u
    refine ⟨t,?_,heap,?_,fun i a b => (keep i a b).trans (Function.update_of_ne b ..)⟩
    · rw [decode,Step.exec,Step.exec,Option.bind_some,Step.exec,ite_eq_right (show u.reg 6 ≠ u.reg 12 from test)]
      exact ev
    rw [bit]
    simp +decide [closedBit,u,Store.put,test]

end Dispatch

end DCH.Unified.Merger.DisjointCoreTwoPhase
