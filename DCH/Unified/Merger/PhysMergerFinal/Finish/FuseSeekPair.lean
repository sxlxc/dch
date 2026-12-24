module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekProbe
public import DCH.Unified.Merger.MergerInit.Tests
import Mathlib.Tactic

/-! Find and compare both candidates for the open marker interval. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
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


open MergerInit.Machine (lift bank Run seq compareX compareX_runs value value_inj)
open CertRefine.PerturbBridge (cmp)

def move : Micro := .seqList [.copy 0 4,.copy 1 0,.copy 4 1]
def pair : Code := .seq 8 (probe false) (.seq 8 (move.toRoutine 8) (probe true))

variable {leftWord rightWord : Word}

theorem pair_runs (a : Found s.heap true i leftWord) (b : Found s.heap false j rightWord)
    (p : s.reg 0 = .ptr j) (q : s.reg 1 = .ptr i) :
    ∃ t, pair.Runs s t 92 s.size ∧ t.heap = s.heap ∧
      t.reg 0 = leftWord ∧ t.reg 1 = rightWord ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨u,done,f,n⟩ := probe_runs b p
  let m := ((u.put 4 rightWord).put 0 (.ptr i)).put 1 rightWord
  have ok : move.exec u = some m := by
    simp +decide [move,m,Step.seqList,Step.exec,Store.put,f.2.1,q,n]
  have one : (move.toRoutine 8).Runs u m 6 u.size := (Step.sound _ _ ok).1.mono (by decide) le_rfl
  have kept : m.heap = s.heap := f.1
  obtain ⟨v,stop,g,l⟩ := probe_runs (s:=m) (kept.symm ▸ a) rfl
  have sz : u.size = s.size := by rw [Store.size,f.1];rfl
  have sz' : m.size = s.size := by rw [Store.size,kept];rfl
  exact ⟨_,(Routine.seq_runs 8 done (Routine.seq_runs 8 one stop)).mono
    (by omega) (by omega),g.1.trans f.1,l,g.2.1,g.2.2.1.trans f.2.2.1⟩

def pull : Micro := .seqList [.read 0 2 4,.read 1 2 5,.const 1 6]
def finish : Micro := .ifEq 6 7 (.seq (.clear 0) (.clear 1)) .skip
def checkX := seq (lift (pull.toRoutine 8)) (seq (compareX 4 5 7)
  (lift (finish.toRoutine 8)))

structure Cached (g : Heap) (v : Loc) : Prop where
  row : Slot g v.addr 2 (.ptr v.cache)
  tag : TaggedPointRow g v.cache v.point

theorem checkX_runs (a : Cached s.heap l) (b : Cached s.heap r)
    (p : s.reg 0 = .ptr l.addr) (q : s.reg 1 = .ptr r.addr) :
    ∃ t, Run checkX s t (predClock polyCmpX + 30) s.size ∧ t.heap = s.heap ∧
      t.reg 0 = (if cmp l.point r.point = .gt then .nil else .ptr l.addr) ∧
      t.reg 1 = (if cmp l.point r.point = .gt then .nil else .ptr r.addr) ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨_,lk,c⟩ := a.row
  obtain ⟨_,rd,d⟩ := b.row
  let u := ((s.put 4 (.ptr l.cache)).put 5 (.ptr r.cache)).put 6 (value .gt)
  let m := u.put 7 (value (cmp l.point r.point))
  have act : pull.exec s = some u := by
    simp +decide [pull,u,Step.seqList,Step.exec,Store.put,p,q,lk,c,rd,d,value,Perturb.Sparse.Physical.encode]
  have one : (pull.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ act).1.mono (by decide) le_rfl
  have two := compareX_runs (s:=u) (a:=4) (b:=5) 7
    (x:=l.point) (y:=r.point) ⟨_,rfl,a.tag⟩ ⟨_,rfl,b.tag⟩
  have end_ : finish.cost ≤ 6 := by decide
  by_cases rev : cmp l.point r.point = .gt
  · have stop : finish.exec m = some ((m.put 0 .nil).put 1 .nil) := by
      simp +decide [finish,m,u,Step.exec,Store.put,rev]
    exact ⟨_,((bank one).then (two.then (bank (Step.sound _ _ stop).1))).mono
      (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),rfl,by rw [ite_eq_left rev];rfl,
      by rw [ite_eq_left rev];rfl,rfl⟩
  have stop : finish.exec m = some m := by
    simp +decide [finish,m,u,Step.exec,Store.put,value_inj,Ne.symm rev]
  exact ⟨_,((bank one).then (two.then (bank (Step.sound _ _ stop).1))).mono
    (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),rfl,by rw [ite_eq_right rev];exact p,
    by rw [ite_eq_right rev];exact q,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
