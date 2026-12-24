module

public import DCH.Unified.Merger.PhysMergerImpl.Contact
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Queue
open PointerBridgeSearch
abbrev R := PtrRegs + 2
abbrev State := Store R 10
abbrev low (i : Fin PtrRegs) := Fin.castAdd 2 i
def cursor : Fin R := Fin.natAdd PtrRegs 0
def null : Fin R := Fin.natAdd PtrRegs 1

structure Ticket where
  addr : ℕ
  data : CertRefine.Row
  slot : ℕ
  old : CertRefine.Row
  query : Update.Query

def headQ (qs : List Ticket) := Arena.front (qs.map Ticket.addr) .nil

def load : Step R 10 := .seqList [
  .read cursor 0 (low rU), .read cursor 1 (low rV), .read cursor 2 (low rZ),
  .read cursor 4 (low rULo), .read cursor 5 (low rUHi),
  .read cursor 6 (low rVLo), .read cursor 7 (low rVHi)]

def stage (s : State) (v : CertRefine.Row) : State :=
  ((((((s.put (low rU) (v 0)).put (low rV) (v 1)).put (low rZ) (v 2)).put
    (low rULo) (v 4)).put (low rUHi) (v 5)).put (low rVLo) (v 6)).put (low rVHi) (v 7)

def finish : Step R 10 := .seqList [
  .read cursor 8 (low rOut), .write (low rOut) 0 (low rU), .write (low rOut) 1 (low rV),
  .read cursor 9 (low rU), .free cursor, .copy (low rU) cursor]

def body : Routine R 10 := .seq null (load.toRoutine null)
  (.seq null (ptrBridgeSearchRoutine.bank 2) (finish.toRoutine null))

def drain : Routine R 10 := repeatWhileNeq cursor null null body

def contact (x : Ticket) (r : SearchResult) : CertRefine.Row :=
  Function.update (Function.update x.old 0 (.ptr (x.query.a r.final.left.atIndex)))
    1 (.ptr (x.query.b r.final.right.atIndex))

def commit (h : Rows 10) (x : Ticket) (r : SearchResult) :=
  (h.insert x.slot (contact x r)).erase x.addr

structure Stored (h base : Rows 10) (pool : Finset Point) (x : Ticket) (next : Word) : Prop where
  cell : h.lookup x.addr = some x.data
  slot : h.lookup x.slot = some x.old
  sep : x.addr ≠ x.slot
  dst : x.data 8 = .ptr x.slot
  link : x.data 9 = next
  args : ∀ s : State, Repair.Ready x.query pool
    ⟨((stage s x.data).base (R:=PtrRegs) (K:=2)).reg,base⟩

variable {s : State} {x : Ticket} {base : Rows 10} {pool : Finset Point} {next : Word}

@[local simp] theorem cur_ne (i : Fin PtrRegs) : cursor ≠ low i := by
  intro e; have a := congrArg Fin.val e; change PtrRegs + 0 = i.val at a;omega
@[local simp] theorem null_ne (i : Fin PtrRegs) : null ≠ low i := by
  intro e; have a := congrArg Fin.val e; change PtrRegs + 1 = i.val at a;omega
@[local simp] theorem diff : null ≠ cursor := by
  intro e; have a := congrArg Fin.val e; change PtrRegs + 1 = PtrRegs + 0 at a;omega
theorem load_runs (lk : s.heap.lookup x.addr = some x.data) (ptr : s.reg cursor = .ptr x.addr) :
    (load.toRoutine null).Runs s (stage s x.data) 13 s.size ∧
    (stage s x.data).reg cursor = s.reg cursor ∧ (stage s x.data).reg null = s.reg null := by
  have ev : load.exec s = some (stage s x.data) := by
    simp +decide [load,Step.seqList,Step.exec,ptr,lk,stage,Store.put]
  exact ⟨(Step.sound _ null ev).1,by simp +decide [stage,Store.put],by simp +decide [stage,Store.put]⟩

theorem finish_runs {r : SearchResult}
    (a : Stored s.heap base pool x next) (ptr : s.reg cursor = .ptr x.addr)
    (left : s.reg (low rU) = .ptr (x.query.a r.final.left.atIndex))
    (right : s.reg (low rV) = .ptr (x.query.b r.final.right.atIndex)) :
    ∃ t, (finish.toRoutine null).Runs s t 11 s.size ∧
      t.heap = commit s.heap x r ∧ t.reg cursor = next ∧ t.reg null = s.reg null := by
  let t : State := ⟨(((s.put (low rOut) (.ptr x.slot)).put (low rU) next).put
    cursor next).reg,commit s.heap x r⟩
  have ev : finish.exec s = some t := by
    have mem := Finmap.mem_of_lookup_eq_some a.cell
    simp +decide [finish,Step.seqList,Step.exec,Store.put,ptr,a.cell,a.dst,a.slot,left,right,
      Finmap.lookup_insert_of_ne _ a.sep,a.link,mem,t,commit,contact]
  exact ⟨t,(Step.sound _ null ev).1,rfl,by simp [t,Store.put],by simp +decide [t,Store.put]⟩

end Queue

end DCH.Unified.Merger.GuardWindow
