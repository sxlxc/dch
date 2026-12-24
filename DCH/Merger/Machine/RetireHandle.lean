module

public import DCH.Merger.Machine.Fragment
public import DCH.Merger.Machine.RegistrationFrame
import Mathlib.Tactic

/-! Remove the old source occurrence after its source neighbors have
been patched. Release its caller base exactly when the opposite source
does not own that same base. A surviving opposite occurrence retains
the public handle and visibility flag. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Retire
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Register
open scoped Classical

def blocks (d : Bool) (b : Fin 5) : Block (Fin 5) := match b.val with
  | 0 => ⟨[.clear 2,.read 0 (side d) 6,.read 6 0 8,.read 0 (side (!d)) 7,.put ⟨0,side d,2⟩,.release 6],.equal 7 2 1 2⟩
  | 1 => ⟨[.release 8,.release 0],.go 4⟩
  | 2 => ⟨[.read 7 0 7,.put ⟨0,0,7⟩],.equal 8 7 4 3⟩
  | 3 => ⟨[.release 8],.go 4⟩
  | _ => ⟨[],.stop⟩

def fragment (d : Bool) : Fragment := ⟨_,instruction (blocks d),entry _ 0,entry _ 4,
  Flow.halt _ (b:=4) rfl rfl ⟨fun _ => .nil,∅⟩⟩

def clearSide (h : Storage) (d : Bool) (a : ℕ) (old : Cell) := (setField h a (side d) .nil).erase old.addr

def kept (h : Storage) (d : Bool) (a : ℕ) (old : Cell) (other : Option Cell) :=
  let k := clearSide h d a old
  match other with
  | none => (k.erase old.base).erase a
  | some y =>
    let n := setField k a 0 (.ptr y.base)
    if old.base=y.base then n else n.erase old.base

def spent (old : Cell) (other : Option Cell) : ℕ := match other with
  | none => 3
  | some y => if old.base=y.base then 1 else 2

def detach (d : Bool) (m : Memory) (a : ℕ) (old : Cell) (other : Option Cell) : Memory :=
  ⟨Function.update (Function.update (Function.update (Function.update m.regs 2 .nil) 6 (.ptr old.addr)) 8 (.ptr old.base))
    7 (ptr (other.map Cell.addr)),clearSide m.heap d a old⟩

theorem release (m : Memory) {i : Fin 10} {a : ℕ} (r : m.regs i=.ptr a) (alive : a∈m.heap.keys) :
    (Op.release i).apply m=some {m with heap:=m.heap.erase a} := by simp [Op.apply,r,Finmap.mem_keys.mp alive]

theorem start (d : Bool) (m : Memory) (a : ℕ) (old : Cell) (other : Option Cell) (base : ℕ)
    (arg : m.regs 0=.ptr a) (fields : Fields m.heap a base (owners d old other)) (row : HasPayload m.heap old) :
    let t := detach d m a old other
    Trace (machine (blocks d)) (state _ (entry _ 0) m) (state _ (entry _ (if other.isSome then 2 else 1)) t) 7 m.heap.keys.card := by
  let z := m.set 2 .nil
  let u := z.set 6 (.ptr old.addr)
  let v := u.set 8 (.ptr old.base)
  let w := v.set 7 (ptr (other.map Cell.addr))
  let t : Memory := {w with heap:=setField m.heap a (side d) .nil}
  have cur : FingerTree.Code.read m.heap a (side d)=some (.ptr old.addr) := by
    have h := fields.shell d
    cases d <;> simpa [owners,Owners.atSide,ptr] using h
  have opp : FingerTree.Code.read m.heap a (side (!d))=some (ptr (other.map Cell.addr)) := by
    have h := fields.shell (!d)
    cases d <;> simpa [owners,Owners.atSide] using h
  have c0 : z.regs 0=.ptr a := by simp [z,Memory.set,Function.update,arg]
  have z1 := doRead (dst:=6) z c0 cur
  have z2 := doRead (dst:=8) u (show u.regs 6=.ptr old.addr by simp [u,Memory.set]) row.1
  have z3 := doRead (src:=0) (dst:=7) v (show v.regs 0=.ptr a by simp [v,u,Memory.set,Function.update,c0]) opp
  obtain ⟨_,la,_⟩ := fetch fields.primary
  have z4 := doWrite (dst:=0) (src:=2) (field:=side d) w
    (show w.regs 0=.ptr a by simp [w,v,u,Memory.set,Function.update,c0]) (Finmap.mem_of_lookup_eq_some la)
  rw [show w.regs 2=.nil by simp [w,v,u,z,Memory.set,Function.update]] at z4
  obtain ⟨_,lq,_⟩ := fetch row.1
  have z5 := release t (show t.regs 6=.ptr old.addr by simp [t,w,v,u,Memory.set,Function.update])
    (show old.addr∈t.heap.keys by simpa [t,set_keys] using (show old.addr∈m.heap.keys from Finmap.mem_of_lookup_eq_some lq))
  have eval_ : runOps m ((blocks d) 0).ops=some (detach d m a old other) := by
    change runOps m [.clear 2,.read 0 (side d) 6,.read 6 0 8,.read 0 (side (!d)) 7,.put ⟨0,side d,2⟩,.release 6]=_
    have h4 : (Op.put ⟨0,side d,2⟩).apply w=some t := z4
    simp [runOps,show (Op.clear 2).apply m=some z from rfl,z1,show z.set 6 (.ptr old.addr)=u from rfl,z2,
      show u.set 8 (.ptr old.base)=v from rfl,z3,show v.set 7 (ptr (other.map Cell.addr))=w from rfl,h4,z5]
    rfl
  have tr := block (blocks d) (b:=0) (dst:=if other.isSome then 2 else 1) (m:=m) (n:=detach d m a old other)
    eval_ (by cases other <;> simp [blocks,Jump.target,detach,Function.update,ptr])
  simpa [blocks,Op.allocations] using tr

end DCH.Merger.Physical.SharedHandle.Retire
