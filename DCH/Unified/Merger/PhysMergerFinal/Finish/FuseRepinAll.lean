module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepinTwo
import Mathlib.Tactic

/-! Write precisely the active incoming pins after a historical refresh. -/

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

theorem Anchored.pins (a : Anchored h job vs) (xs : List Loc) :
    Anchored (putPins job xs h) job vs := by
  induction xs generalizing h with
  | nil => exact a
  | cons v vs ih => exact ih (a.set v)

theorem putPins_append : putPins job (xs ++ ys) h = putPins job ys (putPins job xs h) := by
  induction xs generalizing h with
  | nil => rfl
  | cons v xs ih => rw [List.cons_append,putPins,putPins,ih]

def pinThree := seq pinOne (seq pinSecond pinLast)

theorem pinThree_runs (a : Anchored s.heap job (l::vs)) (args : PinArgs job s)
    (pos : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = optPtr ((l::vs).map Loc.addr).getLast?) :
    ∃ t, Run pinThree s t (3*predClock polyCmpX + 105) s.size ∧
      t.heap = repinned job (l::vs) s.heap ∧ t.reg 2 = s.reg 2 := by
  let r := (l::vs).getLast (by simp)
  have last : (l::vs).getLast? = some r := List.getLast?_eq_some_getLast _
  obtain ⟨u,go,hp,hargs,p,q,r2⟩ := pinOne_runs a args List.mem_cons_self pos
  have a' := a.set l
  rw [←hp] at a'
  obtain ⟨v,go',hp',vargs,q',r2'⟩ := pinSecond_runs a' hargs (p.trans pos) (q.trans hi)
  have a'' := a'.pins (vs.take 1)
  rw [←hp'] at a''
  rw [List.getLast?_map,last] at hi
  obtain ⟨t,go'',hp'',r2''⟩ := pinLast_runs a'' vargs (List.mem_of_getLast? last) (q'.trans (q.trans hi))
  have size : u.size = s.size := by rw [Store.size,hp,setPin,updField_keys]; rfl
  have size' : v.size = u.size := by rw [Store.size,hp',putPins_keys]; rfl
  refine ⟨_,(go.then (go'.then go'')).mono (by omega) (by omega),?_,r2''.trans (r2'.trans r2)⟩
  rw [hp'',hp',hp,repinned,anchors,putPins_append,last]
  rfl

def repin := seq (lift ((Step.clear 15 : Micro).toRoutine 8)) (branch 0 15 idle pinThree)

theorem repin_runs (a : Anchored s.heap job vs) (args : PinArgs job s)
    (pos : s.reg 0 = front (vs.map Loc.addr)) (hi : s.reg 1 = optPtr (vs.map Loc.addr).getLast?) :
    ∃ t, Run repin s t (3*predClock polyCmpX + 110) s.size ∧
      t.heap = repinned job vs s.heap ∧ t.reg 2 = s.reg 2 := by
  let u := s.put 15 .nil
  have read : ((Step.clear 15 : Micro).toRoutine 8).Runs s u 1 s.size :=
    (Step.sound _ _ (by rfl)).1
  have size : u.size = s.size := rfl
  cases vs with
  | nil =>
    have yes : u.reg 0 = u.reg 15 ↔ true = true := iff_of_true pos rfl
    have done : Run idle u u 0 u.size := bank (Routine.skip_runs u)
    have exec := cond (p:=idle) (q:=pinThree) (b:=true) yes done
    exact ⟨_,((bank read).then exec).mono (by omega) (by omega),rfl,rfl⟩
  | cons v vs =>
    have no : u.reg 0 = u.reg 15 ↔ false = true := by
      change s.reg 0 = .nil ↔ _
      simp [pos,front,optPtr]
    obtain ⟨t,go,hp,key⟩ := pinThree_runs (s:=u) a
      ⟨args.origin,args.earlier,args.later⟩ pos hi
    have exec := cond (p:=idle) (q:=pinThree) (b:=false) no go
    exact ⟨_,((bank read).then exec).mono (by omega) (by omega),hp,key⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
