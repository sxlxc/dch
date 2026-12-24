module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepinRows
import Mathlib.Tactic

/-! Classify an enabled cache against the boundary column and install its incoming pin. -/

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

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open MergerInit.Machine (Run compareX compareX_runs value value_inj lift bank seq)
open CertRefine.PerturbBridge (cmp)
variable {job : Job}

structure PinArgs (job : Job) (s : Mem) : Prop where
  origin : s.reg 3 = .ptr job.west.vertex.cache
  earlier : s.reg 4 = .ptr job.earlier
  later : s.reg 5 = .ptr job.later

def loadCache : Micro := .seq (.read 0 2 8) (.const (-1) 7)
def putCache : Micro := .ifEq 6 7 (.write 8 8 4) (.write 8 8 5)
def pinOne := seq (lift (loadCache.toRoutine 8)) (seq (compareX 8 3 6) (lift (putCache.toRoutine 8)))

theorem pinOne_runs (a : Anchored s.heap job vs) (args : PinArgs job s)
    (mv : v ∈ vs) (pos : s.reg 0 = .ptr v.addr) :
    ∃ t, Run pinOne s t (predClock polyCmpX + 30) s.size ∧ t.heap = setPin job v s.heap ∧
      PinArgs job t ∧ t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 := by
  obtain ⟨⟨_,lk,c⟩,tag⟩ := a.get _ mv
  let u := (s.put 8 (.ptr v.cache)).put 7 (value .lt)
  let m := u.put 6 (value (cmp v.point job.west.vertex.point))
  let t : Mem := ⟨m.reg,setPin job v s.heap⟩
  have read : loadCache.exec s = some u := by
    simp +decide [loadCache,Step.exec,Store.put,pos,lk,c,u,value,Perturb.Sparse.Physical.encode]
  have cmpX := compareX_runs (s:=u) (a:=8) (b:=3) 6
    (x:=v.point) (y:=job.west.vertex.point) ⟨_,rfl,tag⟩ ⟨_,args.origin,a.origin⟩
  obtain ⟨_,rd,_⟩ := tag

  have write : putCache.exec m = some t := by
    by_cases lt : cmp v.point job.west.vertex.point = .lt <;>
      simp +decide [putCache,Step.exec,Store.put,t,m,u,claim,lt,setPin,value_inj,rd,
        args.earlier,args.later,updField]
  have read' : (loadCache.toRoutine 8).Runs s u 6 s.size := (Step.sound _ _ read).1.mono (by decide) le_rfl
  have write' : (putCache.toRoutine 8).Runs m t 6 m.size := (Step.sound _ _ write).1.mono (by decide) le_rfl
  exact ⟨t,((bank read').then (cmpX.then (bank write'))).mono (by omega)
    (max_le le_rfl (max_le le_rfl le_rfl)),rfl,⟨args.origin,args.earlier,args.later⟩,rfl,rfl,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
