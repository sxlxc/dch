module
public import DCH.Unified.Merger.SiteWorklistFast.Commit
public import DCH.Unified.Merger.SiteWorklistFast.Stack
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

variable {base : Rows 10} {x : Site} {xs ys : List Site}

/-- The terminal case never opens a suspended splitter and does not
close an open one. Only ownership of its header changes. -/
theorem finish_runs {s : State} (st : Stacks base s (x::xs) ys) :
    ∃ t, finish.Runs s t 47 s.size ∧ Stacks base t xs (archived x (s.reg 34)::ys) := by
  obtain ⟨nil,g,out,rep⟩ := st
  obtain ⟨u,a,f,go,ld,h,d,one,tail,n,o,sz⟩ := pop_runs rep
  let y := archived x (s.reg 34)
  let t := putRow u archiveWires y.cell.row
  let i := u.heap.keys.sup Nat.succ
  have ev : (write archiveWires).exec u = some t := by
    apply write_exec (by decide)
    intro j
    fin_cases j <;> simp [archiveWires,y,archived,SiteRow.row,ld.left,ld.right,ld.head,ld.tail,
      ld.polarity,ld.mode,ld.root,ld.first,ld.last,o]
  have save : ((write archiveWires).toRoutine 33).Runs u t 23 (u.size+1) := (Step.sound _ _ ev).1
  have fresh : i ∉ a ∪ f := h ▸ FingerTree24Mut.fresh_notMem_heap u.heap
  have dg : a.Disjoint g := fun j m l => d j m (tail.sub l)
  have add := tail.grow d
  have t32 : t.reg 32 = u.reg 32 := by simp +decide [t,putRow,archiveWires,Store.put]
  have eq : t.heap = (a ∪ f).insert i y.cell.row := by
    change u.heap.insert i _ = _
    rw [h]
  refine ⟨t,(Routine.seq_runs 33 go save).mono le_rfl (by omega),
    by simp +decide [t,putRow,archiveWires,Store.put,n,nil],(a ∪ g).insert i y.cell.row,?_,?_⟩
  · change FastWorklistRep base (.ptr i) _ _
    exact .cons (x:=y) one out dg (fun m => fresh (add.sub m))
  rw [t32,eq];exact add.addRow fresh _

theorem Owns.nil {g : Rows 10} (one : Owns x g) (z : x.cell.splitterHandle = .nil) :
    x.inner = [] := by
  unfold Owns at one
  split at one
  · obtain ⟨c,tr⟩ := one
    rcases tr with ⟨_,e,_⟩|⟨_,_,_,_,⟨_,p,_⟩,_⟩
    · exact e
    simp [z] at p
  obtain ⟨p,tr,_⟩ := one
  obtain ⟨is,m,eq,_⟩ := tr.unpack
  rcases m with ⟨_,rfl,_⟩|⟨_,addr,_⟩
  · exact eq.symm
  simp [z] at addr

end DCH.Unified.Merger.SiteWorklistFast
