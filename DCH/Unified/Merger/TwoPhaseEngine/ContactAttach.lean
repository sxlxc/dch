module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactMirror
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open GuardWindowBridge Schedule CertRefine Fusion
variable {a b : Event} {h g : Heap} {r : Exact.Query} {events : List Event}


variable {lo hi : BoundRec} {i j : ℕ}

def attach : Step R_tp 10 := .seqList [
  .alloc (port 12),.write (port 12) 0 (port 5),.write (port 12) 1 (slot (arg 3)),
  .write (port 12) 2 (port 8),.write (port 12) 3 (port 9),.write (port 12) 4 (port 10),
  .write (port 12) 7 (port 8),.copy (port 12) (slot (arg 3)),.copy (slot (arg 5)) (port 0)]

def whole (lo hi : BoundRec) (i : ℕ) : BandJob :=
  ⟨i,lo,hi,.ptr lo.vertex.addr,.ptr hi.vertex.addr⟩

theorem attach_runs (left : s.reg (port 8) = .ptr lo.addr)
    (l : s.reg (port 5) = .ptr lo.vertex.addr) (right : s.reg (port 9) = .ptr hi.addr)
    (d : s.reg (port 10) = .ptr hi.vertex.addr) :
    ∃ t i, (attach.toRoutine (port 27)).Runs s t 17 (s.size+1) ∧ i ∉ s.heap ∧
      t.heap = s.heap.insert i ((whole lo hi i).raw (saved s (arg 3))) ∧
      saved t = Function.update (saved s) (arg 3) (.ptr i) ∧ t.reg (port 0) = saved s (arg 5) := by
  let i := s.heap.keys.sup Nat.succ
  let v := (s.put (port 12) (.ptr i)).put (slot (arg 3)) (.ptr i)
  let t : State := ⟨(v.put (port 0) (saved s (arg 5))).reg,s.heap.insert i ((whole lo hi i).raw (saved s (arg 3)))⟩
  have ex : attach.exec s = some t := by
    simp +decide [attach,Step.exec,Step.seqList,Store.put,t,v,i,left,l,right,d,reg_saved,
      Fusion.slots_ne (show (arg 5).val ≠ (arg 3).val from by decide)]
    congr 1;funext k;fin_cases k <;> rfl
  refine ⟨t,i,(Step.sound _ _ ex).1,FingerTree24Mut.fresh_notMem_heap _,rfl,?_,by simp [t,Store.put]⟩
  funext k
  by_cases eq : k = arg 3
  · subst k;simp [reg_saved,t,v,Store.put,apart]
  simp only [reg_saved,t,v,Store.put,Function.update_of_ne eq,
    Function.update_of_ne (Fusion.slots_ne (Fin.val_ne_of_ne eq)),Function.update_of_ne (apart _ _)]

theorem Copied.contains (c : Copied s t east q i j) : Seed.Contains s.heap t.heap := by
  rw [c.heap]
  exact fun _ _ lk => Divide.include_insert c.bound _ _ _ (Divide.include_insert c.line _ _ _ lk)

theorem Copied.rows (c : Copied s t east q i j) :
    t.heap.lookup i = some (lineRow (reflected q i)) ∧
    t.heap.lookup j = some (boundRow (descriptor east q i j)) := by
  have ne : i ≠ j := by
    rintro rfl
    exact c.bound (Finmap.mem_insert.mpr (.inl rfl))
  rw [c.heap,Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_insert,Finmap.lookup_insert]
  exact ⟨rfl,rfl⟩

def saveEast : Step R_tp 10 := .seqList [
  .copy (port 8) (port 9),.copy (port 5) (port 10),.read (port 11) 3 (port 11)]

def shiftTicket (s : State) (a : Event) := ((s.put (port 9) (s.reg (port 8))).put
  (port 10) (s.reg (port 5))).put (port 11) (.ptr a.slot)

theorem saveEast_runs (ptr : s.reg (port 11) = .ptr b.slot) (rd : s.heap.lookup b.slot = some b.row)
    (link : b.row 3 = .ptr a.slot) : (saveEast.toRoutine (port 27)).Runs s (shiftTicket s a) 5 s.size := by
  refine (Step.sound _ _ ?_).1
  simp +decide [saveEast,Step.seqList,Step.exec,shiftTicket,Store.put,ptr,rd,link]

theorem shiftTicket.bank : saved (shiftTicket s a) = saved s := by
  funext k;simp only [shiftTicket,reg_saved,Store.put,Function.update_of_ne (apart _ _)]

end DCH.Unified.Merger.TwoPhaseEngine.Contact
