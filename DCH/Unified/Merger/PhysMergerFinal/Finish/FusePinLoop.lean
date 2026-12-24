module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseScrape
import Mathlib.Tactic

/-! The complete clearing pass runs in time linear in the visible interior, independently of the number of buried vertices. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}


open SpineCore

def pinSweep : Code := repeatWhileNeq 0 1 8 (pinStep.toRoutine 8)

theorem pinStep_runs {del : Option Cut} (a : Reusable x I root h s.heap)
    (ok : Allowed x h) (lane : x.lane d = pre ++ l::(mid ++ z::tail))
    (one : Chunk x h d l mid z del)
    (pos : s.reg 0 = .ptr l.addr) (safe : Safe root r s) :
    ∃ t, (pinStep.toRoutine 8).Runs s t 17 s.size ∧ Safe root r t ∧ t.reg 3 = s.reg 3 ∧
      t.reg 0 = .ptr z.addr ∧
      t.heap = rinse s.heap (mid ++ if z.addr = r.addr then [] else [z]) := by
  obtain ⟨u,go,valid,old,a',hp⟩ := shiftPins_exec a ok lane one pos safe
  have next : Reusable x I root (rinse h mid) u.heap := by
    rw [hp]
    exact a.rinse (d:=d) (fun _ m => by simp [lane,m])
  obtain ⟨t,run,tvalid,before,addr,heap⟩ := wipePin_exec (d:=d) next (by simp [lane]) a' valid
  have body : pinStep.exec s = some t := by rw [pinStep,Step.exec,go,Option.bind_some,run]
  exact ⟨t,(Step.sound _ _ body).1,tvalid,before.trans old,addr,by rw [heap,hp,rinse_append]⟩

theorem pinSweep_runs (a : Reusable x I root h s.heap) (ok : Allowed x h)
    (lane : x.lane d = pre ++ l::(vs ++ r::tail)) (west : l.shortcut = none)
    (east : r.shortcut = none) (pos : s.reg 0 = .ptr l.addr) (safe : Safe root r s)
    (bound : (visibleInside vs).length ≤ n) :
    ∃ t, pinSweep.Runs s t (19*(visibleInside vs).length+20) s.size ∧
      Safe root r t ∧ t.reg 3 = s.reg 3 ∧ t.heap = rinse s.heap vs := by
  induction n using Nat.strong_induction_on generalizing h s l vs pre with
  | h n ih =>
    obtain ⟨mid,z,rest,del,eq,chunk⟩ := first a.state a.geometry lane west east
    have loc : x.lane d = pre ++ l::(mid ++ z::(rest++tail)) := by
      calc
        _ = pre ++ l::((vs++[r])++tail) := by simp [lane]
        _ = _ := by rw [eq];simp
    have more := ends_ne a.state lane
    have ne : s.reg 0 ≠ s.reg 1 := by simp [pos,safe.1,more]
    obtain ⟨u,go,valid,old,cursor,hp⟩ := pinStep_runs a ok loc chunk pos safe
    cases rest using List.reverseRecOn with
    | nil =>
      have len : vs.length = mid.length := by simpa using congrArg List.length eq
      have same := List.append_inj_left eq len
      have end_ : r = z := by simpa using List.append_inj_right eq len
      subst z
      subst mid
      rw [ite_eq_left rfl,List.append_nil] at hp
      rw [chunk.hidden]
      have last : pinSweep.Runs u u 1 u.size := whileNeq_done (cursor.trans valid.1.symm)
      exact ⟨u,(whileNeq_step ne go last).mono (by simp) (by simpa using go.output_size),
        valid,old,hp⟩
    | append_singleton ys last =>
      have eq' : vs++[r] = (mid++z::ys)++[last] := by simpa using eq
      have len : vs.length = (mid++z::ys).length := by
        have n := congrArg List.length eq'
        simp only [List.length_append,List.length_singleton] at n ⊢;omega
      have same := List.append_inj_left eq' len
      have end_ : r = last := by simpa using List.append_inj_right eq' len
      subst last
      subst vs
      have newlane : x.lane d = (pre++l::mid) ++ z::(ys++r::tail) := by simp [lane]
      have fresh := ends_ne a.state newlane
      rw [ite_eq_right fresh] at hp
      have count : (visibleInside (mid++z::ys)).length = (visibleInside ys).length+1 := by
        have no := chunk.hidden
        simp only [visibleInside] at no ⊢
        simp [List.filter_append,no,chunk.east]
      have sub : mid++[z] ⊆ x.lane d := by intro v m; simp [lane] at m ⊢; tauto
      have next : Reusable x I root (rinse h (mid++[z])) u.heap := by
        rw [hp]; exact a.rinse sub
      obtain ⟨t,run,tvalid,before,heap⟩ :=
        ih (visibleInside ys).length (by omega) next ok.rinse newlane chunk.east cursor valid le_rfl
      rw [count]
      refine ⟨t,(whileNeq_step ne go run).mono (by omega) (by simpa using go.output_size),
        tvalid,before.trans old,?_⟩
      rw [heap,hp,←rinse_append,List.append_assoc,List.singleton_append]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
