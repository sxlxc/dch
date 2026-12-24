module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachine
import Mathlib.Tactic

/-! Resume the saved pin assignment after physical shortcut replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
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

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open AdjacentRun
variable {s0 s1 : Board} {job : Job}

def loadOrigins : Short := .seqList [
  .copy (high 4) (low 3), .copy (high 0) (low 4), .copy (high 3) (low 5)]

structure Saved (job : Job) (s : Board) : Prop where
  origin : s.reg (high 4) = .ptr job.west.vertex.cache
  earlier : s.reg (high 0) = .ptr job.earlier
  later : s.reg (high 3) = .ptr job.later

theorem Saved.pass (a : Saved job s0) (eq : persist s1 = persist s0) : Saved job s1 :=
  ⟨(congrFun eq 4).trans a.origin,(congrFun eq 0).trans a.earlier,(congrFun eq 3).trans a.later⟩

theorem loadOrigins_runs (a : Saved job s0) :
    ∃ u, (loadOrigins.toRoutine (low 8)).Runs s0 u 6 s0.size ∧
      PinArgs job (core u) ∧ persist u = persist s0 ∧ u.heap = s0.heap ∧
      u.reg (low 0) = s0.reg (low 0) ∧ u.reg (low 1) = s0.reg (low 1) ∧
      u.reg (low 2) = s0.reg (low 2) := by
  let u := ((s0.put (low 3) (.ptr job.west.vertex.cache)).put (low 4) (.ptr job.earlier)).put
    (low 5) (.ptr job.later)
  have go : loadOrigins.exec s0 = some u := by
    simp [loadOrigins,Step.seqList,Step.exec,Store.put,u,a.origin,a.earlier,a.later]
  refine ⟨u,(Step.sound _ _ go).1.mono (by decide) le_rfl,⟨rfl,rfl,rfl⟩,?_,rfl,rfl,rfl,rfl⟩
  funext i
  change u.reg (high i) = s0.reg (high i)
  simp [u,Store.put]

def reinstate : Prog := chain (loadOrigins.toRoutine (low 8)) (stage repin)

theorem reinstate_runs (a : Anchored s0.heap job vs) (args : Saved job s0)
    (pos : s0.reg (low 0) = front (vs.map Loc.addr))
    (hi : s0.reg (low 1) = optPtr (vs.map Loc.addr).getLast?) :
    ∃ s1, reinstate.Runs s0 s1 (3*predClock polyCmpX+120) s0.size ∧
      s1.heap = repinned job vs s0.heap ∧ persist s1 = persist s0 ∧
      s1.reg (low 2) = s0.reg (low 2) := by
  obtain ⟨u,read,f,keep,hp,p,q,r⟩ := loadOrigins_runs args
  have hit : Anchored (core u).heap job vs := by change Anchored u.heap _ _; rw [hp];exact a
  obtain ⟨t,go,h,tag⟩ := repin_runs hit f (p.trans pos) (q.trans hi)
  obtain ⟨s1,done,eq,g⟩ := stage_runs go
  have size : (core u).size = s0.size := by change u.size = _; rw [Store.size,hp];rfl
  exact ⟨s1,(Routine.seq_runs (low 8) read done).mono (by omega) (by omega),
    (congrArg Store.heap eq).trans (h.trans (congrArg (repinned job vs) hp)),g.trans keep,
    (congrArg (fun z => z.reg 2) eq).trans (tag.trans r)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
