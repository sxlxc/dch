module
public import DCH.Unified.Merger.SiteWorklistFast.Contact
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

def cut (b : Bool) (s : State) := if b then s.reg 36 else s.reg 35
def edge (b : Bool) (s : State) := if b then s.reg 38 else s.reg 37

def fragment (b : Bool) (s : State) (w cur : Word) : Site :=
  let l := if b then w else s.reg 35
  let r := if b then s.reg 36 else w
  let lo := if b then cur else s.reg 37
  let hi := if b then s.reg 38 else cur
  ⟨⟨s.reg 34,l,r,lo,hi,true,true,.nil,.nil,.nil⟩,[],0,false,false⟩

def emitWires (b : Bool) : Wires :=
  if b then ![34,41,36,42,38,43,43,33,33,33] else ![34,35,41,37,42,43,43,33,33,33]

def emit (b : Bool) : Micro := .seq (.const 1 43) (write (emitWires b))

def Tag (s t : State) (w cur : Word) :=
  t.reg 41 = w ∧ t.reg 42 = cur ∧ t.reg 33 = .nil ∧
    ∀ i : Fin 48, 34 ≤ i.val → i.val ≤ 38 → t.reg i = s.reg i

variable {s t : State} {b : Bool} {base g : Rows 10} {xs ys : List Site} {w cur : Word}

theorem emit_runs (tags : Tag s t w cur) (out : FastWorklistRep base (s.reg 34) ys g)
    (tail : FastWorklistRep g (t.reg 32) xs t.heap) (b : Bool) :
    ∃ u, ((emit b).toRoutine 33).Runs t u 25 (t.size+1) ∧
      Stacks base u xs (fragment b s w cur::ys) := by
  obtain ⟨pw,pc,nil,keep⟩ := tags
  let x := fragment b s w cur
  let u := putRow (t.put 43 (.scalar 1)) (emitWires b) x.cell.row
  have ev : (emit b).exec t = some u := by
    rw [emit,Step.exec,Step.exec,Option.bind_some]
    apply write_exec (by cases b <;> decide)
    intro i
    cases b <;> fin_cases i <;> simp +decide [Store.put,emitWires,SiteRow.row,x,fragment,
      Splitter.bitWord,keep,pw,pc,nil]
  let i := freshId t
  have n : i ∉ t.heap := FingerTree24Mut.fresh_notMem_heap _
  have fresh : i ∉ (∅ : Rows 10) ∪ g := by
    rw [Finmap.empty_union]; exact fun m => n (tail.sub m)
  have one : Owns x ∅ := ⟨allBoth [],.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  have arch : FastWorklistRep base (.ptr i) (x::ys) (g.insert i x.cell.row) := by
    simpa only [Finmap.empty_union] using FastWorklistRep.cons one out
      (show (∅ : Rows 10).Disjoint g from fun _ h => (Finmap.notMem_empty h).elim) fresh
  have z : u.reg 33 = .nil := by cases b <;> simp +decide [u,putRow,emitWires,Store.put,nil]
  have p : u.reg 34 = .ptr i := by cases b <;> rfl
  have q : u.reg 32 = t.reg 32 := by cases b <;> rfl
  exact ⟨u,(Step.sound _ _ ev).1,z,_,by rw [p];exact arch,by rw [q];exact tail.addRow n _⟩

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
