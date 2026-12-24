module

public import DCH.Unified.Merger.GuardWindowBridge.Anchors
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Schedule
open Queue PointerBridgeSearch

structure Event where
  slot : ℕ
  row : CertRefine.Row
  query : Update.Query

def Event.ticket (e : Event) (es : Entries) (i : ℕ) (next : Word) : Ticket :=
  let p := anchors es (e.row 0) (e.row 1)
  let v := Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0 p.1) 1 p.2
  let r := Function.update (Function.update (Function.update v 2 (e.row 2)) 4 (e.row 4)) 5 (e.row 5)
  let w := Function.update (Function.update r 6 (e.row 6)) 7 (e.row 7)
  ⟨i,Function.update (Function.update w 8 (.ptr e.slot)) 9 next,e.slot,e.row,e.query⟩

/-- Abstract chain storage and search feasibility, independent of the
register values in the running builder. Slots 4–7 are exclusive fences. -/
structure Valid (base : Rows 10) (pool : Finset Point) (es : Entries) (e : Event) : Prop where
  search : ∃ regs, Repair.Ready e.query pool ⟨regs,base⟩
  start : anchors es (e.row 0) (e.row 1) =
    (.ptr (e.query.a e.query.start.left.atIndex),.ptr (e.query.b e.query.start.right.atIndex))
  divider : e.row 2 = .ptr e.query.sep
  ul : e.row 4 = (PtrWindow.ofWindow e.query.a e.query.A.length e.query.start.left).loPtr
  uh : e.row 5 = (PtrWindow.ofWindow e.query.a e.query.A.length e.query.start.left).hiPtr
  vl : e.row 6 = (PtrWindow.ofWindow e.query.b e.query.B.length e.query.start.right).loPtr
  vh : e.row 7 = (PtrWindow.ofWindow e.query.b e.query.B.length e.query.start.right).hiPtr

variable {base h : Rows 10} {pool : Finset Point} {es : Entries} {e : Event}
    {i : ℕ} {next : Word} {s : Mem}

theorem make (v : Valid base pool es e) (lk : h.lookup e.slot = some e.row) (ne : i ≠ e.slot) :
    let q := e.ticket es i next
    Stored (h.insert i q.data) base pool q next := by
  intro q
  obtain ⟨regs,a⟩ := v.search
  refine ⟨Finmap.lookup_insert _,(Finmap.lookup_insert_of_ne _ ne.symm).trans lk,ne,
    by simp +decide [q,Event.ticket],by simp [q,Event.ticket],?_⟩
  intro u
  refine ⟨a.ap,a.bp,a.zp,a.left,a.right,a.divider,?_,?_,?_,?_,?_,?_,?_,a.valid⟩
  all_goals simp +decide [q,Event.ticket,stage,Store.base,Store.put,v.start,v.divider,v.ul,v.uh,v.vl,v.vh]

def emit : Step 16 10 := .seqList [
  .read 0 2 2,.read 0 4 4,.read 0 5 5,.read 0 6 12,.read 0 7 7,.read 0 3 3,
  .alloc 1,.write 1 0 10,.write 1 1 11,.write 1 2 2,.write 1 4 4,
  .write 1 5 5,.write 1 6 12,.write 1 7 7,.write 1 8 0,.write 1 9 6,
  .copy 1 6,.copy 3 0]

theorem emit_runs (ptr : s.reg 0 = .ptr e.slot) (lk : s.heap.lookup e.slot = some e.row)
    (ch : (s.reg 10,s.reg 11) = anchors es (e.row 0) (e.row 1)) :
    let q := e.ticket es (s.heap.keys.sup Nat.succ) (s.reg 6)
    ∃ t, (emit.toRoutine 8).Runs s t 35 (s.size+1) ∧
      t.heap = s.heap.insert q.addr q.data ∧ t.reg 0 = e.row 3 ∧ t.reg 6 = .ptr q.addr ∧
      t.reg 8 = s.reg 8 ∧ t.reg 9 = s.reg 9 := by
  intro q
  let r := e.row
  let u := (((((s.put 2 (r 2)).put 4 (r 4)).put 5 (r 5)).put 12 (r 6)).put 7 (r 7)).put 3 (r 3)
  let t : Mem := ⟨(((u.put 1 (.ptr q.addr)).put 6 (.ptr q.addr)).put 0 (r 3)).reg,
    s.heap.insert q.addr q.data⟩
  have ev : emit.exec s = some t := by
    simp +decide [emit,Step.seqList,Step.exec,Store.put,ptr,lk,t,u,r,q,Event.ticket,← ch]
  exact ⟨t,(Step.sound _ _ ev).1,rfl,by simp +decide [t,u,Store.put,r]⟩

end Schedule

end DCH.Unified.Merger.GuardWindowBridge
