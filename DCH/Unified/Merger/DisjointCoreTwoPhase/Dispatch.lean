module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Pop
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

def emit (a : Action) : Splitter.Micro := .const a.tag 13

def select : Splitter.Micro :=
  .ifEq 4 9 (.ifEq 11 10 (emit (.walk false)) (emit .reopen))
    (.ifEq 5 9 (.ifEq 11 10 (emit (.walk true)) (emit .reopen))
      (.ifEq 4 8 (emit (.ray false))
        (.ifEq 5 8 (emit (.ray true))
          (.ifEq 7 10 (emit .terminal)
            (.ifEq 11 10 (emit (.probe false)) (emit (.probe true)))))))

theorem select_exec {s : Splitter.Mem} {closed : Bool}
    (pend : s.reg 8 = .scalar Kind.awaiting.code)
    (inv : s.reg 9 = .scalar Kind.inverted.code) (zero : s.reg 10 = .nil)
    (flag : s.reg 11 = (if closed then .scalar Kind.awaiting.code else .nil)) :
    select.exec s =
      some (s.put 13 (.scalar (choose (s.reg 4) (s.reg 5) (s.reg 7) closed).tag)) := by
  cases closed <;> simp only [select,emit,Step.exec,pend,inv,zero,flag,choose] <;>
    split_ifs <;> first | rfl | contradiction

def code : Splitter.Code := .seq 27 (pop.toRoutine 27)
  (.seq 27 ((decode modes).toRoutine 27) (select.toRoutine 27))

theorem code_runs {s : Splitter.Mem} {z : SiteData} {p q l r w a b : Word}
    (pos : s.reg 0 = .ptr z.addr)
    (site : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (lo : s.heap.lookup z.lo.addr = some (boundRow z.lo a))
    (hi : s.heap.lookup z.hi.addr = some (boundRow z.hi b)) :
    ∃ t, code.Runs s t 55 s.size ∧ t.heap = s.heap.insert z.addr (siteRow z p q l r) ∧
      t.reg 0 = .ptr z.addr ∧ t.reg 1 = w ∧ t.reg 6 = z.flags ∧
      t.reg 7 = z.handle ∧ t.reg 13 = .scalar (action z).tag := by
  let u : Splitter.Mem := ⟨(readState s z w).reg,s.heap.insert z.addr (siteRow z p q l r)⟩
  have one : (pop.toRoutine 27).Runs s u 21 s.size := pop_runs pos site lo hi
  obtain ⟨v,ev,heap,flag,k⟩ := decode_exec modes u
  have two : ((decode modes).toRoutine 27).Runs u v 25 u.size := (Step.sound _ _ ev).1
  change v.reg 11 = (if closedBit z.flags modes then .scalar Kind.awaiting.code else .nil) at flag
  rw [closedBit_flags] at flag
  have h := select_exec (s:=v) (k 8 (by decide) (by decide))
    (k 9 (by decide) (by decide)) (k 10 (by decide) (by decide)) flag
  rw [k 4 (by decide) (by decide),k 5 (by decide) (by decide),k 7 (by decide) (by decide)] at h
  have three : (select.toRoutine 27).Runs v (v.put 13 (.scalar (action z).tag)) 7 v.size :=
    (Step.sound _ _ h).1
  have sz := one.output_size
  have sz' := two.output_size
  exact ⟨_,(Routine.seq_runs 27 one (Routine.seq_runs 27 two three)).mono le_rfl
    (by omega),heap,(k 0 (by decide) (by decide)).trans pos,k 1 (by decide) (by decide),
    k 6 (by decide) (by decide),k 7 (by decide) (by decide),rfl⟩

end Dispatch

def popAndClassifyRoutine := embed Dispatch.code

/-- The worklist successor is in port 1. The old header is detached
and its action code is returned in port 13. -/
theorem popAndClassifyRoutine_runs {s : State} {z : SiteData} {p q l r w a b : Word}
    (pos : (low s).reg 0 = .ptr z.addr)
    (site : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (lo : s.heap.lookup z.lo.addr = some (boundRow z.lo a))
    (hi : s.heap.lookup z.hi.addr = some (boundRow z.hi b)) :
    ∃ t, popAndClassifyRoutine.Runs s t 55 s.size ∧ saved t = saved s ∧
      t.heap = s.heap.insert z.addr (siteRow z p q l r) ∧
      (low t).reg 0 = .ptr z.addr ∧ (low t).reg 1 = w ∧ (low t).reg 6 = z.flags ∧
      (low t).reg 7 = z.handle ∧ (low t).reg 13 = .scalar (Dispatch.action z).tag := by
  obtain ⟨u,go,h,out⟩ := Dispatch.code_runs pos site lo hi
  obtain ⟨t,run,eq,k⟩ := embed_runs go
  have heap : t.heap = u.heap := congrArg Store.heap eq
  exact ⟨t,run,k,heap.trans h,by rw [eq];exact out⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
