module

public import DCH.Merger.Machine.PartnerSeparation
import Mathlib.Tactic

/-! Save the public replacement arguments in the directory and fetch
the opposite chain finger from its permanent header. The two scratch
words allow the same program to resume the public splice after scanning
and registration have consumed their cursors. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Discovery
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def saveOps (d : Bool) : List Op :=
  [.put ⟨9,5,0⟩,.put ⟨9,6,1⟩,.copy 1 0,.read 9 (side (!d)) 1,.read 1 1 1,.clear 2]
def stash (h : Storage) (dir handle : ℕ) (packet : Word) := setField (setField h dir 5 (.ptr handle)) dir 6 packet
def saved (m : Memory) (dir handle : ℕ) (xs ys : List Cell) : Memory :=
  ⟨Function.update (Function.update (Function.update m.regs 0 (head xs)) 1 (head ys)) 2 .nil,stash m.heap dir handle (head xs)⟩

theorem unchanged (h : Storage) (dir handle : ℕ) (packet : Word) (a : ℕ) (f : Fin 9) (away : a≠dir ∨ (f≠5 ∧ f≠6)) :
    FingerTree.Code.read (stash h dir handle packet) a f=FingerTree.Code.read h a f :=
  (read_set_other _ _ _ _ _ _ (away.imp_right And.right)).trans (read_set_other _ _ _ _ _ _ (away.imp_right And.left))

theorem save (d : Bool) (m : Memory) {dir handle other : ℕ} {xs ys : List Cell} (hd : m.regs 9=.ptr dir)
    (arg : m.regs 0=.ptr handle) (pkt : m.regs 1=head xs)
    (root : FingerTree.Code.read m.heap dir (side (!d))=some (.ptr other))
    (first : FingerTree.Code.read m.heap other 1=some (head ys)) :
    let n := saved m dir handle xs ys
    (Fragment.straight (saveOps d)).Runs m n 7 m.heap.keys.card ∧ Partners.Finger n xs ys ∧ n.regs 9=.ptr dir ∧
    FingerTree.Code.read n.heap dir 5=some (.ptr handle) ∧ FingerTree.Code.read n.heap dir 6=some (head xs) ∧
    n.heap.keys=m.heap.keys := by
  obtain ⟨_,lk,_⟩ := fetch root
  have live : dir∈m.heap.keys := Finmap.mem_of_lookup_eq_some lk
  let h := setField m.heap dir 5 (.ptr handle)
  let s : Memory := {m with heap:=h}
  let t : Memory := {m with heap:=stash m.heap dir handle (head xs)}
  let u := t.set 0 (head xs)
  let v := u.set 1 (.ptr other)
  let w := v.set 1 (head ys)
  have one := doWrite (dst:=9) (src:=0) (field:=5) m hd live
  rw [arg] at one
  have one' : (Op.put ⟨9,5,0⟩).apply m=some s := one
  have two := doWrite (dst:=9) (src:=1) (field:=6) s hd (show dir∈h.keys by simpa [h,set_keys] using live)
  rw [show s.regs 1=head xs from pkt] at two
  have two' : (Op.put ⟨9,6,1⟩).apply s=some t := two
  have three : (Op.copy 1 0).apply t=some u := by simp [Op.apply,t,u,Memory.set,pkt]
  have four := doRead (src:=9) (dst:=1) u (show u.regs 9=.ptr dir by simp [u,t,Memory.set,Function.update,hd])
    ((unchanged _ _ _ _ _ _ (.inr (by cases d <;> decide))).trans root)
  have five := doRead (src:=1) (dst:=1) v (show v.regs 1=.ptr other by simp [v,Memory.set])
    ((unchanged _ _ _ _ _ _ (.inr (by decide))).trans first)
  have four' : (Op.read 9 (side (!d)) 1).apply u=some v := four
  have five' : (Op.read 1 1 1).apply v=some w := five
  have six : (Op.clear 2).apply w=some (saved m dir handle xs ys) := by
    simp [Op.apply,w,v,u,t,saved,Memory.set,Function.update_idem]
  have trace_ := Fragment.straight_run (m:=m) (n:=saved m dir handle xs ys) (ops:=saveOps d) (by
    simp [saveOps,runOps,one',two',three,four',five',six])
  refine ⟨by simpa [saveOps,Op.allocations] using trace_,by constructor <;> simp [saved,Function.update],
    by simp [saved,Function.update,hd],?_,?_,by simp [saved,stash,set_keys]⟩
  · exact (read_set_other _ _ _ _ _ _ (.inr (by decide))).trans (by simp [set_read live])
  · simp [saved,stash,set_read (by simpa [set_keys] using live : dir∈(setField m.heap dir 5 (.ptr handle)).keys)]

def scanner : Fragment := ⟨_,instruction Partners.blocks,entry _ 0,entry _ 10,
  Flow.halt _ (b:=10) rfl rfl ⟨fun _ => .nil,∅⟩⟩

def rewind := Fragment.straight [.read 9 6 0]
def restore := Fragment.straight [.read 9 5 0,.read 9 6 1]
def program (d : Bool) := (Fragment.straight (saveOps d)).seq (scanner.seq (rewind.seq ((Register.packet d).seq restore)))

theorem rewind_run (m : Memory) (dir : ℕ) (xs : List Cell) (hd : m.regs 9=.ptr dir) (arg : FingerTree.Code.read m.heap dir 6=some (head xs)) :
    rewind.Runs m (m.set 0 (head xs)) 2 m.heap.keys.card := by
  have rd := doRead (dst:=0) m hd arg
  simpa [rewind,Op.allocations] using Fragment.straight_run (m:=m) (n:=m.set 0 (head xs)) (ops:=[.read 9 6 0]) (by simp [runOps,rd])

theorem restore_run (m : Memory) (dir handle : ℕ) (xs : List Cell) (hd : m.regs 9=.ptr dir)
    (arg : FingerTree.Code.read m.heap dir 5=some (.ptr handle)) (pkt : FingerTree.Code.read m.heap dir 6=some (head xs)) :
    restore.Runs m ((m.set 0 (.ptr handle)).set 1 (head xs)) 3 m.heap.keys.card := by
  let t := m.set 0 (.ptr handle)
  have one := doRead (dst:=0) m hd arg
  have two := doRead (src:=9) (dst:=1) t (show t.regs 9=.ptr dir by simp [t,Memory.set,Function.update,hd]) pkt
  simpa [restore,Op.allocations] using Fragment.straight_run (m:=m) (n:=t.set 1 (head xs)) (ops:=[.read 9 5 0,.read 9 6 1]) (by
    simp [runOps,one,show m.set 0 (.ptr handle)=t from rfl,two])

end DCH.Merger.Physical.SharedHandle.Discovery
