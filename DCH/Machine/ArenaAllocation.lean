module

public import DCH.Machine.ArenaFields
import Mathlib.Tactic

/-! The arena allocator attaches each freshly allocated data row to
the ownership list without allocating a separate accounting record. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Arena
open HeapFrame RecordFields Merger.Physical.BridgeCode
open scoped Classical

def Reachable (h : Rows F) (w : Word) := w=.nil ∨ ∃ a∈h,w=.ptr a

theorem head_reachable {h : Rows F} {e xs} (ok : Resident h e xs) : Reachable h (front xs .nil) := by
  cases xs with | nil => exact .inl rfl | cons a xs => exact .inr ⟨a,ok.live (.head _),rfl⟩

theorem writeLink_exec (regs : Fin (R+4)→Word) (e : Extra 2) {h : Rows F} (slot src : Fin (R+4))
    (field : Fin 2) {a : ℕ} (at_ : regs slot=.ptr a) (live : a∈h) :
    (Script.atom (.write slot (Fin.natAdd F field) src) : Code R F).exec (wrap regs e h)=
      some (wrap regs (setLink e (regs slot) field (regs src)) h) := by
  obtain ⟨v,rd⟩ := Finmap.mem_iff.mp live
  simp [wrap,Script.exec,Atom.exec,at_,rd,setLink_heap e rd]

def patchLink (slot : Fin (R+4)) (field : Fin 2) (src : Fin (R+4)) : Code R F :=
  .branch (.equal slot (null R)) .skip (.atom (.write slot (Fin.natAdd F field) src))

theorem patchLink_exec (regs : Fin (R+4)→Word) (e : Extra 2) {h : Rows F}
    (slot src : Fin (R+4)) (field : Fin 2) (zero : regs (null R)=.nil) (accessible : Reachable h (regs slot)) :
    (patchLink slot field src).exec (wrap regs e h)=some (wrap regs (setLink e (regs slot) field (regs src)) h) := by
  rcases accessible with empty | ⟨a,live,addr⟩
  · simp [patchLink,Script.exec,Comparison.target,wrap,zero,empty,setLink]
  · have ev := writeLink_exec regs e slot src field addr live
    simpa [patchLink,Script.exec,Comparison.target,wrap,zero,addr] using ev

def attach (r : Fin R) : Code R F := .seq (.atom (.write (port r) (after F) (head R)))
  (.seq (patchLink (head R) 0 (port r)) (assign (.copy (port r) (head R))))
def alloc (r : Fin R) : Routine (R+4) (F+2) := .seq (head R) (blankPtr (port r)) ((attach r).code (head R))

def asHead (regs : Fin (R+4)→Word) (d : Fin R) (a : ℕ) :=
  Function.update (Function.update regs (port d) (.ptr a)) (head R) (.ptr a)

private theorem new_links (e : Extra 2) (w : Word) (a : ℕ) :
    setLink (cleared e a) (.ptr a) 1 w=Function.update e a ![.nil,w] := by
  funext i j
  by_cases eq : i=a
  · subst i;fin_cases j <;> simp [setLink,cleared]
  · simp [cleared,setLink,Function.update_of_ne eq]

theorem port_ne (r : Fin R) (j : Fin 4) : port r≠Fin.natAdd R j :=
  fun eq => by have ne := congrArg Fin.val eq;simp [port] at ne;omega

theorem alloc_runs (regs : Fin (R+4)→Word) (e : Extra 2) (h : Rows F) (xs : List ℕ) (r : Fin R)
    (owned : Resident h e xs) (first : regs (head R)=front xs .nil) (zero : regs (null R)=.nil) :
    let a := h.keys.sup Nat.succ
    let k := h.insert a (fun _ => .nil)
    (alloc r).Runs (wrap regs e h) (wrap (asHead regs r a) (inserted e xs a) k) 10 (h.keys.card+1) := by
  let a := h.keys.sup Nat.succ
  let k := h.insert a (fun _ => .nil)
  let v := Function.update regs (port r) (.ptr a)
  have fresh : a∉h.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)
  have vr : v (port r)=.ptr a := Function.update_self ..
  have head_ : v (head R)=front xs .nil := (Function.update_of_ne (port_ne r 0).symm ..).trans first
  have zv : v (null R)=.nil := (Function.update_of_ne (port_ne r 3).symm ..).trans zero
  have make : (blankPtr (F:=F) (port r)).Runs (wrap regs e h) (wrap v (cleared e a) k) 1 (h.keys.card+1) := by
    simpa only [wrap,keys,Store.size,allocate e h a fresh,k,a,v] using blankPtr_runs (wrap regs e h) (port r)
  let links := Function.update e a ![.nil,front xs .nil]
  have wr := writeLink_exec (h:=k) v (cleared e a) (port r) (head R) 1 vr (Finmap.mem_insert.mpr (.inl rfl))
  change (Script.atom (.write (port r) (after F) (head R)) : Code R F).exec _=_ at wr
  rw [vr,head_,new_links] at wr
  have live : Reachable k (v (head R)) := by
    rw [head_]
    rcases head_reachable owned with hn | ⟨i,live,eq⟩
    · exact .inl hn
    · exact .inr ⟨i,Finmap.mem_insert.mpr (.inr live),eq⟩
  have patch := patchLink_exec v links (head R) (port r) 0 zv live
  rw [head_,vr] at patch
  have ev : (attach r).exec (wrap v (cleared e a) k)=some (wrap (asHead regs r a) (inserted e xs a) k) := by
    rw [attach,Script.exec,wr,Option.bind_some,Script.exec,patch,Option.bind_some]
    simp [assign,Script.exec,Atom.exec,Assignment.eval,Store.put,wrap,asHead,v,links,inserted]
  have done_ := Routine.seq_runs (head R) make ((attach r).sound (head R) ev).1
  have size : (wrap v (cleared e a) k).size≤h.keys.card+1 := make.output_size
  exact done_.mono (by change 8≤10;decide) (max_le le_rfl size)

end DCH.PointerMachine.Arena
