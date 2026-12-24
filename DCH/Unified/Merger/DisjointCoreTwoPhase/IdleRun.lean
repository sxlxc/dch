module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Engine Fusion Dispatch
open scoped Classical

variable {side : Bool}

open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack

variable {s t : State} {d : WindowData} {I J : Inputs} {K G : Finset Point}
    {old work peak : ℕ} {xs ys : List SiteData} {L : List Point}
    {τ : Params} {A B : List Point} {U V : Finset Shortcut} {events : List Event}

theorem schedule_empty_iff : ScheduleAt [] τ I J ↔ J.equalities ⊆ I.equalities := by
  constructor
  · rintro ⟨_,moved,_,_,_,eq,_⟩ p m
    by_contra bad
    have h := (show p ∈ (J.equalities \ I.equalities) from ⟨m,bad⟩)
    have e := Set.mem_union_left (moved : Set Point) h
    rw [← eq] at e
    simp at e
  intro sub
  refine ⟨fun _ => (0,0),∅,by simp,by simp,by simp,?_,by simp,by simp⟩
  simp [Set.sdiff_eq_empty.mpr sub]

theorem idle_run (side : Bool) (input : OpenedFrame s d J G old []) :
    ∃ t, (twoPhaseCoreRoutine side).Runs s t 114 s.size ∧ t.heap = s.heap ∧
      t.reg (port 0) = .nil ∧ ∃ f, Split t.heap d.directory f ∧
        Nonempty (QueueInput (queueMem t) [] f f) := by
  have bank : ExitBank s s := ⟨input.retired_nil,rfl,rfl⟩
  obtain ⟨t,go,hp,head,nil,dir⟩ := empty_drains side input.head input.zero input.initial
    input.jobs_nil input.events_nil bank.reclaimed
  exact ⟨t,go,hp,head,terminal_queue_ready input (by rw [hp];simp) head nil dir⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
