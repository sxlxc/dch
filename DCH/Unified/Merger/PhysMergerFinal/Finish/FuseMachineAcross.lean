module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineRow
import Mathlib.Tactic

/-! Read the two exposures of a selected corner from its adjacent cells. -/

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



open Seek
variable {s0 s1 : Board} {job : Job} {z y : SiteData} {stop next : Word}
  {zs : List SiteData}

def beginAcross : Short := .seqList [
  .read (high 0) 3 (low 1),.read (high 2) 2 (low 0),
  .read (low 1) 1 (high 4),.copy (high 2) (high 3)]

theorem beginAcross_runs (a : RowState z stop (.ptr y.addr) s0)
    (tag : s0.reg (low 2) = .ptr root) (rd : Header s0.heap z (.ptr y.addr))
    (rd' : Header s0.heap y next) :
    ∃ s1, (beginAcross.toRoutine (low 8)).Runs s0 s1 10 s0.size ∧ s1.heap = s0.heap ∧
      RowState z stop (.ptr y.addr) s1 ∧ Addressed (across z y) root s1 := by
  obtain ⟨⟨_,p,_,v,_⟩,_,⟨_,r,_,c⟩,_⟩ := rd
  obtain ⟨_,q,u,_⟩ := rd'.site
  let d := (((s0.put (low 1) (.ptr z.hi.addr)).put (low 0) (.ptr y.lo.addr)).put
    (high 4) (.ptr z.hi.vertex.cache)).put (high 3) (.ptr y.addr)
  have exec : beginAcross.exec s0 = some d := by
    simp +decide [beginAcross,Step.seqList,Step.exec,Store.put,d,a.first,a.next_,p,v,q,u,r,c]
  refine ⟨_,(Step.sound _ _ exec).1.mono (by decide) le_rfl,rfl,⟨?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩
  all_goals simp +decide [d,Store.put,across,a.first,a.next_,a.until_,a.kind,a.side,a.two,a.one,tag]

def bySide : Prog := ifEq (high 6) (high 8) (step false) (step true)

theorem bySide_runs {n m : ℕ} (a : RowState z stop next s0)
    (go : (step (!z.polarity)).Runs s0 s1 n m) :
    bySide.Runs s0 s1 (n+1) (max s0.size m) := by
  cases eq : z.polarity with
  | false =>
    have ne : s0.reg (high 6) ≠ s0.reg (high 8) := by simp [a.side,a.one,eq,TieBookWrapper.bit]
    rw [eq] at go
    exact ifEq_false ne go
  | true =>
    have same : s0.reg (high 6) = s0.reg (high 8) := by rw [a.side,a.one,eq]; rfl
    rw [eq] at go
    exact ifEq_true same go

def advance : Prog := rCopy (high 2) (high 0)

theorem advance_runs (a : RowState z stop (cursor stop zs) s0)
    (tag : s0.reg (low 2) = .ptr root) :
    ∃ s1, advance.Runs s0 s1 1 s0.size ∧ s1.heap = s0.heap ∧ Queued root stop zs s1 := by
  refine ⟨_,rCopy_runs _ _ _,rfl,⟨?_,?_,?_⟩⟩
  all_goals simp +decide [Store.put,tag,a.until_,a.next_]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
