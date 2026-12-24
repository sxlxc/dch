module

public import DCH.Parametric.TicketTreeSearch
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Read the owner in the matching ticket row. Include register setup,
the whole search, the payload read and both transfers of control. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


variable {h frame : ArenaRows} {d : Directory} {b : TicketBook} {p : Point}
  {owners : LineMap.Table} {addr : Address → ℕ} {i : Address}

def owner : Ops := .seq 0 begin_ (.seq 0 search (Atom.read 5 2 18).code)

theorem owner_runs (s : Full) (heap : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (rep : Local h s d b) (x : s.reg 6=.scalar p.1) (y : s.reg 13=.scalar p.2)
    (one : Unique d b) (links : Matches d owners addr) (target : owners.find? (toLex p)=some i) :
    ∃ t,owner.Runs s t (fee d.tree.depth+52) s.size ∧ t.heap=s.heap ∧
      Local h t d b ∧ t.reg 18=.ptr (addr i) ∧
      ∃a∈d.ids,d.coord a=p ∧ t.reg 5=.ptr a := by
  have model := (rep.attach heap dis).directory
  have arg : Argument s d p := ⟨rep.root_,x,y⟩
  obtain ⟨a,u,go,same,root_,w,m,key,link,n,e,hd⟩ :=
    search_runs (loaded s b.next) model (input_loaded arg b) one links target
  have r : (Arena.project (F:=4) s.heap).lookup u=some (d.row u) := model.rows u m
  rw [Arena.project_lookup] at r
  obtain ⟨row,lk,eq⟩ := Option.map_eq_some_iff.mp r
  have slot : row 2=.ptr (addr i) := (congrFun eq 2).trans link
  change a.heap=s.heap at same
  let t := a.put 18 (.ptr (addr i))
  have step : (Atom.read 5 2 18).exec a=some t := by
    simp [Atom.exec,w,same,lk,slot,t]
  have run := Routine.seq_runs 0 (begin_runs s rep.count)
    (Routine.seq_runs 0 go (Atom.sound step).1)
  have sz : a.size=s.size := by simp [Store.size,same]
  refine ⟨t,run.mono (by omega) ?_,same,⟨rep.model,.inr ?_,root_⟩,rfl,u,m,key,w⟩
  · rw [sz]
    exact max_le le_rfl (max_le le_rfl le_rfl)
  · exact ⟨n,e⟩

end DCH.Parametric.Outer.Catalog.TicketTree
