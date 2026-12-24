module
public import DCH.Unified.Merger.SiteWorklistFast.WalkStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical

namespace Inversion

/-- A crossing is stored by its incident samples. At an outer stop,
1 and 6 distinguish the outer witness from the next inner point. The
two facing color pointers (fields 2 and 3) are both nil at equality. -/
def contact (s : State) : Row :=
  ![.nil,s.reg 1,.nil,.nil,s.reg 3,s.reg 30,.nil,.nil,s.reg 6,s.reg 5]

def contactWires : Wires := ![41,1,33,33,3,30,33,33,6,5]
def contactCode : Micro := .seq (.clear 41) (write contactWires)
def record (s : State) := putRow (s.put 41 .nil) contactWires (contact s)
def freshId (s : State) := s.heap.keys.sup Nat.succ

theorem contact_runs {s : State} (nil : s.reg 33 = .nil) :
    (contactCode.toRoutine 33).Runs s (record s) 25 (s.size+1) := by
  suffices ev : contactCode.exec s = some (record s) from (Step.sound _ _ ev).1
  simp +decide [contactCode,record,Step.exec,write,Step.seqList,contactWires,Store.put,putRow,nil]
  congr 1
  funext i
  fin_cases i <;> simp [contact]

theorem record_frame {s : State} {base g f a : Rows 10} {xs ys : List Site}
    {is : List Item} {q : ℕ}
    (out : FastWorklistRep base (s.reg 34) ys g) (tail : FastWorklistRep g (s.reg 32) xs f)
    (tr : SplitterFast.Ready (low s) is q a f) :
    let i := freshId s
    i ∉ base ∧ FastWorklistRep (base.insert i (contact s)) (s.reg 34) ys (g.insert i (contact s)) ∧
    FastWorklistRep (g.insert i (contact s)) (s.reg 32) xs (f.insert i (contact s)) ∧
    (record s).heap = a ∪ f.insert i (contact s) ∧ a.Disjoint (f.insert i (contact s)) := by
  intro i
  have heap : s.heap = a ∪ f := tr.heap
  have n : i ∉ a ∪ f := heap ▸ FingerTree24Mut.fresh_notMem_heap s.heap
  obtain ⟨na,nf⟩ := not_or.mp (mt Finmap.mem_union.mpr n)
  have ng : i ∉ g := fun m => nf (tail.sub m)
  refine ⟨fun m => ng (out.sub m),out.addRow ng _,tail.addRow nf _,?_,?_⟩
  · change s.heap.insert i _ = _
    rw [heap,rows_union_comm tr.disj,rows_insert_union na,
      rows_union_comm (FingerTree24Mut.rows_disjoint_insert_left (rows_disjoint_comm tr.disj) na)]
  exact rows_disjoint_comm (FingerTree24Mut.rows_disjoint_insert_left (rows_disjoint_comm tr.disj) na)

theorem record_stable {s : State} (i : Fin 48) (a : i ≠ 41) (b : i ≠ 47) :
    (record s).reg i = s.reg i := by
  simp [record,putRow,contactWires,Store.put,a,b]

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
