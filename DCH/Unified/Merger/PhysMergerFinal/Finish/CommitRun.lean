module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JoinSteps
import all DCH.Unified.Merger.DisjointCoreBack.Pipeline
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Repair
variable {p : Plan} {flip : Bool} {v : TieBookWrapper.Data} {ps : List Point} {f : Heap}
  {t : Store DisjointCoreBack.StageWidth 10} {rs : List SearchResult} {H h : Heap}
  {regs : Fin R_core → Word}

def overhead := Shorten.commitTime + 14 + (1 + CutUndo.scrubCost) + 2000 + Margin.price + 1

set_option maxHeartbeats 1800000 in
theorem body_runs
    {log : Journal} {book : Indexing.Old.Journal} (first : Stitched p rs log book t)
    (done : PreparedCommit log book flip p.hull.pre regs t.heap H)
    (a : IndexedHull.Input flip p.x (installed p.jumps p.jobs) p.hull p.jobs v ps H h f) :
    ∃ u, (body flip).Runs (p.input regs) u (p.work rs ps.length + overhead + 7*ps.length) (p.size+ps.length) ∧
      u.reg rootPort = .ptr p.hull.root ∧ u.reg ∘ access = regs ∘ serviceSlot ∧
      Delivery flip v ps u.heap (p.hull.heap v ps h) f (u.reg zero) := by
  obtain ⟨r,eq,saved,go⟩ := first regs done.1 done.2.1
  obtain ⟨k,i,next,link,rfl⟩ := done.2.2
  have movedCore : Executed r t.heap k := by unfold Executed;rw [eq];exact next
  have clean := detachHull_runs (z:=p.hull) p.jobs link
  obtain ⟨z,run_,top,out,_⟩ := IndexedHull.program_runs a
  rw [detached_keys] at run_
  have run := (Routine.seq_runs (Banks.right 16 16 8) clean run_).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl)
  let halt := hullArgs p.hull p.jobs
  let right := Banks.store t.reg halt t.heap
  let moved := Banks.store t.reg z.reg z.heap
  let u : Store R_back 10 := Banks.store r moved.reg z.heap
  let y := u.put zero (u.reg (resultPort 0))
  have commit : (updateCore.bank Total).Runs (Banks.store r right.reg t.heap)
      (Banks.store r right.reg k) Shorten.commitTime t.heap.keys.card :=
    updateCore.bank_runs right.reg (executeCore movedCore)
  have emit : (splice flip).Runs (Banks.store r right.reg k) u
      (7+1+(7*p.jobs.length+46*ps.length+34)) (k.keys.card+ps.length) :=
    Banks.right_runs (a:=r) (Banks.right_runs (a:=t.reg) run)
  have copy := rCopy_runs u (resultPort 0) zero
  have last := rCopy_runs y (resultPort 9) rootPort
  have sz : t.heap.keys.card ≤ p.size := go.output_size
  have hsz : k.keys.card ≤ p.size := (executeCore movedCore).output_size.trans sz
  have small : k.keys.card + ps.length ≤ p.size+ps.length := Nat.add_le_add_right hsz _
  have maxu : u.size ≤ p.size+ps.length := run.output_size.trans small
  have maxy : y.size ≤ p.size+ps.length := maxu
  have ne : rootPort ≠ zero := fun e => by have := congrArg Fin.val e;change 9 = 0 at this;omega
  have diff : resultPort 9 ≠ zero := by
    intro e
    have bad := congrArg Fin.val e
    change R_core + (DisjointCoreBack.src 9).val = 0 at bad
    have := hregs;omega
  have ret := DisjointCoreBack.copies u (c:=resultPort 0) ne diff
  have words (i : Fin 16) : u.reg (resultPort i) = z.reg (Banks.right 16 16 i) :=
    (Banks.right_reg r moved.reg z.heap _).trans (Banks.right_reg t.reg z.reg z.heap _)
  refine ⟨_,(Routine.seq_runs zero go (Routine.seq_runs zero commit
    (Routine.seq_runs zero emit (Routine.seq_runs zero copy last)))).mono
    (by unfold Plan.work overhead;omega)
    (max_le (Nat.le_add_right ..) (max_le (sz.trans (Nat.le_add_right ..))
      (max_le small (max_le maxu maxy)))),ret.2.trans ((words _).trans top),?_,?_⟩
  · funext i
    change Function.update y.reg rootPort _ (access i) = _
    rw [Function.update_of_ne (notRoot i)]
    change Function.update u.reg zero _ (access i) = _
    rw [Function.update_of_ne (notZero i)]
    exact (Banks.left_reg r moved.reg z.heap (serviceSlot i)).trans (congrFun saved i)
  rw [ret.1,words]
  exact out

end Repair

end DCH.Unified.Merger.PhysMergerFinal.Finish
