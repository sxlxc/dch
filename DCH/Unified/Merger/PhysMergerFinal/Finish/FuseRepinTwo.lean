module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepinOne
import Mathlib.Tactic

/-! Only a non-singleton run has a second anchor. -/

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



open MergerInit.Machine (Run branch lift seq cond bank)
variable {job : Job}

def idle := lift (Routine.skip 16 10)
def pinSecond := branch 0 1 idle (seq (lift ((Step.read 0 1 0 : Micro).toRoutine 8)) pinOne)
def pinLast := seq (lift ((Step.copy 1 0 : Micro).toRoutine 8)) pinOne

theorem pinSecond_runs (a : Anchored s.heap job (l::vs)) (args : PinArgs job s)
    (pos : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = optPtr ((l::vs).map Loc.addr).getLast?) :
    ∃ t, Run pinSecond s t (predClock polyCmpX + 36) s.size ∧
      t.heap = putPins job (vs.take 1) s.heap ∧ PinArgs job t ∧
      t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 := by
  cases vs with
  | nil =>
    have yes : s.reg 0 = s.reg 1 ↔ true = true := iff_of_true (pos.trans hi.symm) rfl
    have done : Run idle s s 0 s.size := bank (Routine.skip_runs s)
    have exec := cond (p:=idle) (q:=seq (lift ((Step.read 0 1 0 : Micro).toRoutine 8)) pinOne)
      (b:=true) yes done
    exact ⟨_,exec.mono (by omega) (by omega),rfl,args,rfl,rfl⟩
  | cons v vs =>
    let r := (v::vs).getLast (by simp)
    have stop : (v::vs).getLast? = some r := List.getLast?_eq_some_getLast _
    have last : (l::v::vs).getLast? = some r := by simpa using stop
    rw [List.getLast?_map,last] at hi
    change s.reg 1 = .ptr r.addr at hi

    have ne : l.addr ≠ r.addr := by
      have off := (List.nodup_cons.mp a.distinct).1
      intro eq
      exact off (eq ▸ List.mem_map_of_mem (f:=Loc.addr) (List.mem_of_getLast? stop))
    have no : s.reg 0 = s.reg 1 ↔ false = true := by simp [pos,hi,ne]
    obtain ⟨_,rd,ptr⟩ := a.adjacent l v vs rfl
    let u := s.put 0 (.ptr v.addr)
    have go : ((Step.read 0 1 0 : Micro).toRoutine 8).Runs s u 1 s.size :=
      (Step.sound _ _ (by simp [u,Step.exec,pos,rd,ptr])).1
    obtain ⟨t,run,hp,hargs,_,r1,r2⟩ := pinOne_runs (s:=u) (v:=v)
      a ⟨args.origin,args.earlier,args.later⟩ (by simp) rfl
    have exec := cond (p:=idle) (q:=seq (lift ((Step.read 0 1 0 : Micro).toRoutine 8)) pinOne)
      (b:=false) no ((bank go).then run)
    have size : u.size = s.size := rfl
    exact ⟨_,exec.mono (by omega) (by omega),hp,hargs,r1,r2⟩

theorem pinLast_runs (a : Anchored s.heap job vs) (args : PinArgs job s)
    (mem : r ∈ vs) (hi : s.reg 1 = .ptr r.addr) :
    ∃ t, Run pinLast s t (predClock polyCmpX + 34) s.size ∧
      t.heap = setPin job r s.heap ∧ t.reg 2 = s.reg 2 := by
  let u := s.put 0 (.ptr r.addr)
  have go : ((Step.copy 1 0 : Micro).toRoutine 8).Runs s u 1 s.size :=
    (Step.sound _ _ (by simp [u,Step.exec,hi])).1
  obtain ⟨t,run,hp,_,_,_,r2⟩ := pinOne_runs (s:=u) a
    ⟨args.origin,args.earlier,args.later⟩ mem rfl
  exact ⟨_,((bank go).then run).mono (by omega) (max_le le_rfl le_rfl),hp,r2⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
