module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseApply
import Mathlib.Tactic

/-! Refresh an entire eligible interval, allowing every endpoint and length case. -/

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


/-- Input registers 0 and 1 give the first and last eligible locator, or
both are nil. Register 2 holds the root. All three survive. -/
def program (d : Bool) : Code :=
  .seq 8 ((Step.clear 8 : Micro).toRoutine 8) (ifEq 0 8 (.skip 16 10) (process d))

def charge (us : List Loc) (gone : List Cut) :=
  43 * ((visibleInside us).length + gone.length) + 100

theorem program_runs (a : State x root h)
    (links : ∀ b, Links h root b (x.cuts b)) (mask : Compressed x h s.heap)
    (lane : x.lane d = pre ++ vs ++ tail)
    (west : Separate vs pre) (east : Separate vs tail)
    (lo : s.reg 0 = front (vs.map Loc.addr))
    (hi : s.reg 1 = optPtr (vs.map Loc.addr).getLast?) (tag : s.reg 2 = .ptr root) :
    ∃ t dst g gone,
      (program d).Runs s t (charge vs gone) (s.size+3) ∧
      Processed x h root d vs dst g t gone ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 := by
  let u := s.put 8 .nil
  have init : ((Step.clear 8 : Micro).toRoutine 8).Runs s u 1 s.size :=
    (Step.sound _ _ (by rfl)).1
  have sz : u.size = s.size := rfl
  cases vs with
  | nil =>
    have eq : u.reg 0 = u.reg 8 := lo
    have done := ifEq_true (Q:=process d) eq (Routine.skip_runs u)
    exact ⟨u,x,h,[],(Routine.seq_runs 8 init done).mono
      (by unfold charge;omega) (by omega),⟨a,links,mask,.inl ⟨rfl,rfl,rfl,rfl⟩⟩,rfl,rfl,rfl⟩
  | cons l vs =>
    let r := (l::vs).getLast (by simp)
    have stop : (l::vs).getLast? = some r := List.getLast?_eq_some_getLast _
    rw [List.getLast?_map,stop] at hi
    change s.reg 1 = .ptr r.addr at hi
    change s.reg 0 = .ptr l.addr at lo
    have ne : u.reg 0 ≠ u.reg 8 := by
      change s.reg 0 ≠ .nil
      simp [lo]
    obtain ⟨m,del,cs,k,remove,p,left,right,key⟩ :=
      strip_runs (s:=u) a links mask lane stop west east lo hi tag
    obtain ⟨t,dst,g,put,out,cursor,stop_,hdr⟩ := place_runs p lane stop left right key
    have branch := ifEq_false (P:=Routine.skip 16 10) ne (Routine.seq_runs 8 remove put)
    have live := remove.output_size
    exact ⟨t,dst,g,del,(Routine.seq_runs 8 init branch).mono
      (by unfold charge;omega) (by omega),⟨out.state,out.links,out.compressed,
        .inr ⟨cs,k,m.heap,p,out⟩⟩,cursor.trans lo.symm,stop_.trans hi.symm,hdr.trans tag.symm⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
