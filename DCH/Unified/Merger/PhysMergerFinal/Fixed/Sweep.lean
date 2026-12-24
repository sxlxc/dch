module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Ledger
import Mathlib.Tactic

/-! Bound the entire stationary descriptor pass by a constant times the patch length plus one. Traversal uses the current queue links, including rows left after trimming. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Fixed
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {v r q : State} {y x : SiteData} {g g' : Heap} {a : Enclosed w t}
  {pre post ys zs : List SiteData} {j : ℕ}

open DCH.Unified.JoinDelete (rCopy_runs whileNeq_done whileNeq_step)

theorem Regs.put (args : Regs w v) (ptr : Word) : Regs w (v.put (high 0) ptr) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    simp (disch:=apply Fusion.slots_ne;decide)
      only [bankRegs,Fusion.reg_saved,high,Store.put,Function.update_of_ne]
    first | exact args.west | exact args.stop | exact args.zero

def stepTime (n : ℕ) := advanceTime n + 1 + 1

theorem step_runs (args : Regs w v) (head : bankRegs v 0 = .ptr y.addr)
    (src : Source a v.heap y) (work : Refresh.Working w v.heap (y::ys)) :
    ∃ r x, (step b).Runs v r (stepTime xs.length) v.size ∧ Regs w r ∧
      bankRegs r 16 = bankRegs v 16 ∧ bankRegs r 0 = DisjointCore.front (ys.map SiteData.addr) ∧
      Updated a v.heap r.heap y x := by
  have nd := work.nd
  have off := work.off
  rw [List.flatMap_cons] at nd off
  obtain ⟨u,x,go,k,done⟩ := advance_runs args head work.work.1 (List.nodup_append.mp nd).1
    work.inc (fun i m => off i (List.mem_append_left _ m)) src
  obtain ⟨_,_,_,_,_,_,read,_⟩ := done.preserved.head _ work.work.1
  have ptr : u.reg (high 0) = .ptr x.addr := by
    rw [done.preserved.fields.addr]
    exact (k.upper 0 (by decide)).trans head
  let r := u.put (high 0) (DisjointCore.front (ys.map SiteData.addr))
  have ev : shift.exec u = some r := Step.exec_read _ _ _ ptr read
  exact ⟨r,x,(Routine.seq_runs _ go (Step.sound _ _ ev).1).mono le_rfl
    (max_le le_rfl go.output_size),(args.keep k).put _,(show bankRegs r 16 = bankRegs u 16 from
      Function.update_of_ne (by apply Fusion.slots_ne;decide : high 16 ≠ high 0) _ _).trans
      (k.upper 16 (by decide)),Function.update_self ..,done⟩

theorem loop_runs (args : Regs w v) (head : bankRegs v 0 = DisjointCore.front (ys.map SiteData.addr))
    (src : ∀ y ∈ ys, Source a v.heap y) (work : Refresh.Working w v.heap ys) :
    ∃ r zs, (loop b).Runs v r ((stepTime xs.length + 2)*ys.length + 1) v.size ∧
      bankRegs r 16 = bankRegs v 16 ∧ Result a v.heap r.heap ys zs := by
  induction ys generalizing v with
  | nil =>
    have stop : v.reg (high 0) = v.reg (high 15) := head.trans args.zero.symm
    exact ⟨v,[],(whileNeq_done stop).mono (by simp) le_rfl,rfl,Result.empty ..⟩
  | cons y ys ih =>
    change bankRegs v 0 = .ptr y.addr at head
    have ne : v.reg (high 0) ≠ v.reg (high 15) := by
      change bankRegs v 0 ≠ bankRegs v 15
      rw [head,args.zero];simp
    obtain ⟨u,x,go,regs,keep,next,edit⟩ := step_runs args head (src _ List.mem_cons_self) work
    obtain ⟨inputs,tail⟩ := tail_work src work edit.preserved
    obtain ⟨r,zs,run,k,res⟩ := ih regs next inputs tail
    exact ⟨_,_,(whileNeq_step ne go run).mono (by rw [List.length_cons,Nat.mul_succ];omega)
      (max_le (max_le le_rfl le_rfl) (max_le go.output_size go.output_size)),
      k.trans keep,res.cons work edit⟩

theorem cost (n m : ℕ) (small : m ≤ 24) :
    1 + 1 + ((stepTime n + 2)*m + 1) ≤ sweepRate * (1+n) := by
  have le := Nat.mul_le_mul_left (stepTime n + 2) small
  apply le_trans (Nat.add_le_add_left (Nat.add_le_add_right le 1) 2)
  unfold sweepRate stepRate stepTime advanceTime bothTime Meter.time
  generalize Meter.bodyFee false = l
  generalize Meter.bodyFee true = r
  nlinarith

theorem sweep_runs (args : Regs w v) (head : bankRegs v 16 = DisjointCore.front (ys.map SiteData.addr))
    (src : ∀ y ∈ ys, Source a v.heap y) (work : Refresh.Working w v.heap ys)
    (small : ys.length ≤ 24) :
    ∃ r zs, (sweep b).Runs v r (sweepRate * (1+xs.length)) v.size ∧ Swept a v r ys zs := by
  let u := v.put (high 0) (bankRegs v 16)
  have call := rCopy_runs v (high 16) (high 0)
  have key : bankRegs u 16 = bankRegs v 16 :=
    Function.update_of_ne (by apply Fusion.slots_ne;decide : high 16 ≠ high 0) _ _
  have start : bankRegs u 0 = bankRegs v 16 := Function.update_self ..
  obtain ⟨r,zs,go,keep,res⟩ := loop_runs (v:=u) (args.put _) (start.trans head) src work
  exact ⟨r,zs,(Routine.seq_runs _ call go).mono (cost _ _ small) (max_le le_rfl le_rfl),
    Result.finish (v:=v) (r:=r) res work (keep.trans (key.trans head))⟩

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
