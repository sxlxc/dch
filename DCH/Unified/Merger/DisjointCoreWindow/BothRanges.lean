module
public import DCH.Unified.Merger.DisjointCoreWindow.GuardRanges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open TaggedLane
open FingerTree24Mut (Step)
open Cursor (ranges Valid)

def second : Step 124 10 := .seq (.copy 15 17) (.copy 16 18)

def fetchBoth (b : Bool) : Step 124 10 := .seq (fill b) (.seq second (fill (!b)))

def table (ws : Bool → Interval) (d : Bool) := (ws d).ends

theorem table_valid (ws : Bool → Interval) : Valid (table ws) (fun d => (ws d).lane) :=
  fun d => (ws d).slice

def Both (s : State) (b : Bool) (ws : Bool → Interval) :=
  guards s (ws b) ∧ (∃ j, Tagged s.heap (ws (!b)).lane j) ∧
    s.reg 15 = .ptr (ws (!b)).lo.node ∧ s.reg 16 = .ptr (ws (!b)).hi.node

variable {s : State} {b : Bool} {ws : Bool → Interval}

theorem fetchBoth_exec (rd : Both s b ws) :
    ∃ t, (fetchBoth b).exec s = some t ∧ t.heap = s.heap ∧ ranges t = table ws ∧
      ∀ i, i = 1 ∨ 19 ≤ i.val ∧ i.val ≤ 21 ∨ 24 ≤ i.val → t.reg i = s.reg i := by
  obtain ⟨first,path,l,r⟩ := rd
  obtain ⟨v,go,hp,left,_,keep⟩ := fill_exec first b
  let u := (v.put 17 (v.reg 15)).put 18 (v.reg 16)
  have ev : second.exec v = some u := rfl
  have snd : guards u (ws (!b)) := by
    refine ⟨by change ∃ j, Tagged v.heap _ j;rw [hp];exact path,?_,?_⟩
    · exact (keep 15 (by decide)).trans l
    exact (keep 16 (by decide)).trans r
  obtain ⟨t,run,eq,right,other,save⟩ := fill_exec snd (!b)
  rw [Bool.not_not] at other
  have same : ranges u = ranges v := by funext d;cases d <;> rfl
  refine ⟨t,?_,eq.trans hp,?_,?_⟩
  · rw [fetchBoth,Step.exec,go,Option.bind_some,Step.exec,ev,Option.bind_some,run]
  · funext d
    by_cases e : d = b
    · subst d;rw [other,same];exact left
    rw [show d = !b by cases d <;> cases b <;> first | rfl | contradiction]
    exact right
  intro i m
  rw [save i (by omega),← keep i (by omega)]
  simp [u,Store.put,show i ≠ 17 by omega,show i ≠ 18 by omega]

def readBoth (b : Bool) : Routine R_win 10 := ((fetchBoth b).toRoutine 8).bank spare

theorem readBoth_runs {s : Store R_win 10} (rd : Both (windowBank s) b ws) :
    ∃ t, (readBoth b).Runs s t 43 s.size ∧ t.heap = s.heap ∧ ranges (windowBank t) = table ws ∧
      ∀ i : Fin 124, i = 1 ∨ 19 ≤ i.val ∧ i.val ≤ 21 ∨ 24 ≤ i.val → t.reg (win i) = s.reg (win i) := by
  obtain ⟨t,ev,hp,both,keep⟩ := fetchBoth_exec rd
  have run := (Step.sound _ 8 ev).1
  have cost : (fetchBoth b).cost = 43 := by cases b <;> decide
  have room : (fetchBoth b).allocs = 0 := by cases b <;> decide
  rw [cost,room,Nat.add_zero] at run
  let extra := s.extra (R:=124) (K:=spare)
  have call := ((fetchBoth b).toRoutine 8).bank_runs extra run
  rw [show (windowBank s).extend extra = s from Store.extend_base _] at call
  refine ⟨_,call,hp,?_,?_⟩
  · exact (congrArg ranges (Store.base_extend t extra)).trans both
  intro i m
  simpa [Store.extend,win,windowBank,Store.base] using keep i m

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
