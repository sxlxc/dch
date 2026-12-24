module

public import DCH.Unified.Merger.SiteWorklist.Contact
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion
open Splitter (OpenTreeRep)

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

theorem emit_runs (tags : Tag s t w cur) (out : WorklistRep base (s.reg 34) ys g)
    (tail : WorklistRep g (t.reg 32) xs t.heap) (b : Bool) :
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
  have one : x.Owns ∅ := ⟨allBoth [],.inl ⟨rfl,rfl,rfl,rfl⟩⟩
  have arch : WorklistRep base (.ptr i) (x::ys) (g.insert i x.cell.row) := by
    simpa only [Finmap.empty_union] using WorklistRep.cons one out
      (show (∅ : Rows 10).Disjoint g from fun _ h => (Finmap.notMem_empty h).elim) fresh
  have z : u.reg 33 = .nil := by cases b <;> simp +decide [u,putRow,emitWires,Store.put,nil]
  have p : u.reg 34 = .ptr i := by cases b <;> rfl
  have q : u.reg 32 = t.reg 32 := by cases b <;> rfl
  exact ⟨u,(Step.sound _ _ ev).1,z,_,by rw [p];exact arch,by rw [q];exact tail.addRow n _⟩

end Inversion

end DCH.Unified.Merger.SiteWorklist
