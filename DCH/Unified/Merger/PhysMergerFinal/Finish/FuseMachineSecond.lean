module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseMachineAccess
import Mathlib.Tactic

/-! The second job of an ordinary cell uses the next cell as well. -/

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



open SpineCore (spine)
variable {s0 s1 : Board} {job : Job} {z y : SiteData} {stop next : Word}
  {pre_ post_ zs : List SiteData} {old src dst : Data} {P : Data → Heap → Prop}
  {js : List Job} {ticks : ℕ}

def second : Prog := chain (beginAcross.toRoutine (low 8)) bySide
def finishCell : Prog := ifEq (high 2) (high 1) (.skip width 10)
  (ifEq (high 5) (high 7) second (.skip width 10))

theorem second_runs (a : Access I root P src)
    (ready : Executing I P old src x h (across z y::js)) (mask : Compressed x h s0.heap)
    (seq : spine src = pre_ ++ (z::y::zs) ++ post_)
    (hdr : RowState z stop (.ptr y.addr) s0) (tag : s0.reg (low 2) = .ptr root) :
    ∃ s1 dst g ticks, second.Runs s0 s1 (rate * ticks+12) (s0.size+3) ∧
      Action I root (across z y) x h dst g ticks ∧ Compressed dst g s1.heap ∧
      RowState z stop (.ptr y.addr) s1 ∧ s1.reg (low 2) = .ptr root := by
  obtain ⟨u,read,hp,loc,args⟩ := beginAcross_runs hdr tag (rowOf a ready mask seq)
    (rowOf a ready mask (show spine src = (pre_++[z]) ++ (y::zs) ++ post_ by simp [seq]))
  obtain ⟨s1,dst,g,ticks,go,p,k,live,key⟩ := invoke a ready
    (show Compressed x h u.heap by rw [hp]; exact mask) args loc rfl
  have size : u.size = s0.size := by rw [Store.size,hp];rfl
  exact ⟨_,_,_,_,(Routine.seq_runs (low 8) read go).mono (by omega) (by omega),p,k,live,key⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Machine
