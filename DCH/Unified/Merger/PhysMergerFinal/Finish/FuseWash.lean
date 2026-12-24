module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCleanLoop
import Mathlib.Tactic

/-! Clear stale pins, leaving the eligible range and register frame available for replacement. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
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



def wash : Code := .seq 8 (start.toRoutine 8) (.seq 8 washLoop (rewind.toRoutine 8))

theorem wash_runs (a : State x root h)
    (links : ∀ b, Links h root b (x.cuts b)) (mask : Compressed x h s.heap) (ok : Allowed x h)
    (lane : x.lane d = pre ++ vs ++ tail)
    (west : Separate vs pre) (east : Separate vs tail)
    (lo : s.reg 0 = front (vs.map Loc.addr))
    (hi : s.reg 1 = optPtr (vs.map Loc.addr).getLast?) (tag : s.reg 2 = .ptr root) :
    ∃ t, wash.Runs s t (20 * score vs + 10) s.size ∧ t.heap = rinse s.heap vs ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 := by
  let u := ((s.put 3 (s.reg 0)).put 4 (.scalar 1)).put 8 .nil
  have setup : start.exec s = some u := by simp [start,Step.seqList,Step.exec,u]
  have one : (start.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ setup).1
  have run : ∃ v, washLoop.Runs u v (20 * score vs + 1) u.size ∧ v.reg 1 = s.reg 1 ∧
      v.reg 2 = s.reg 2 ∧ v.reg 3 = s.reg 0 ∧ v.heap = rinse s.heap vs := by
    cases vs with
    | nil =>
      have done : washLoop.Runs u u 1 u.size := whileNeq_done lo
      exact ⟨u,done.mono (by omega) le_rfl,rfl,rfl,rfl,rfl⟩
    | cons l vs =>
      let r := (l::vs).getLast (by simp)
      have stop : (l::vs).getLast? = some r := List.getLast?_eq_some_getLast _
      rw [List.getLast?_map,stop] at hi
      obtain ⟨v,go,valid,left,hp⟩ := washLoop_runs (s:=u)
        a links mask ok lane west east (fun _ => stop) lo ⟨hi,tag,rfl,rfl⟩ le_rfl
      exact ⟨v,go,valid.1.trans hi.symm,valid.2.1.trans tag.symm,left,hp⟩
  obtain ⟨v,go,stop,key,reg,hp⟩ := run
  have back : (rewind.toRoutine 8).Runs v (v.put 0 (s.reg 0)) 1 v.size :=
    (Step.sound _ _ (by rw [rewind,Step.exec,reg])).1
  have size : u.size = s.size := rfl
  have pk := go.output_size
  exact ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 go back)).mono (by omega) (by omega),
    hp,rfl,stop,key⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
