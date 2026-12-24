module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepinAll
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepinAccess
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseWashProgram
import Mathlib.Tactic

/-! The marker sweep saves a nine-word register frame across every gap. -/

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



open MergerInit.Machine (K Run)
abbrev width := 16+K+9
abbrev Board := Store width 10
abbrev Prog := Routine width 10
abbrev Short := Step width 10
def low (i : Fin 16) : Fin width := Fin.castAdd 9 (Fin.castAdd K i)
def high (i : Fin 9) : Fin width := Fin.natAdd (16+K) i
def persist (s : Board) := s.extra (R:=16+K) (K:=9)
def core (s : Board) : Mem := (s.base (R:=16+K) (K:=9)).base (R:=16) (K:=K)

@[simp] theorem low_ne (i : Fin 16) (j : Fin 9) : low i ≠ high j := by
  intro eq
  have val := congrArg Fin.val eq
  simp [low,high] at val
  omega

@[simp] theorem high_ne (i : Fin 9) (j : Fin 16) : high i ≠ low j := (low_ne _ _).symm

@[simp] theorem low_eq {i j : Fin 16} : low i = low j ↔ i = j := by
  simp [low,Fin.ext_iff]

@[simp] theorem high_eq {i j : Fin 9} : high i = high j ↔ i = j := by
  simp [high,Fin.ext_iff]

variable {s0 s1 : Board} {job : Job}

def stage (p : MergerInit.Machine.Code) : Prog := p.bank 9
def chain (p q : Prog) : Prog := .seq (low 8) p q

theorem stage_runs {p : MergerInit.Machine.Code} {n k : ℕ}
    (go : Run p (core s0) t n k) :
    ∃ u, (stage p).Runs s0 u n k ∧ core u = t ∧ persist u = persist s0 := by
  let q := s0.base (R:=16+K) (K:=9)
  obtain ⟨e,run⟩ := go (q.extra (R:=16) (K:=K))
  change p.Runs ((q.base (R:=16) (K:=K)).extend (q.extra (R:=16) (K:=K))) _ _ _ at run
  rw [Store.extend_base] at run
  have done := p.bank_runs (persist s0) run
  rw [show q.extend (persist s0) = s0 from Store.extend_base (R:=16+K) (K:=9) _] at done
  refine ⟨_,done,?_,?_⟩
  · simp [core]
  funext i
  simp [persist,Store.extra,Store.extend]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
