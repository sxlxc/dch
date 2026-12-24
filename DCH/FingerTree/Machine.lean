module

public import DCH.FingerTree.Groups
public import DCH.Machine
import Mathlib.Tactic

/-! Bounded-record pointer-machine bytecode for a local tree rewrite.
All destination and value registers and written fields are immediate operands
of the program text. The program can only write an address supplied in a register. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code
open PointerMachine

/-- The first seven fields store previous, next, parent and the four ordered
child pointers. The two remaining fields hold the low and high search keys. -/
structure Put where
  dest : Fin 10
  field : Fin 9
  src : Fin 10

abbrev machine (code : List Put) : PointerMachine where
  registers := 10
  fields := 9
  labels := code.length+1
  code := fun pc => if h : pc.val < code.length then
    let op := code[pc.val]
    .write op.dest op.field op.src ⟨pc.val+1,by omega⟩
    else .halt

abbrev Storage := Finmap (fun _ : ℕ => Fin 9 → Word)
abbrev Registers := Fin 10 → Word

def change (regs : Registers) (op : Put) (mem : Storage) : Option Storage := do
  let .ptr addr := regs op.dest | none
  let rec ← mem.lookup addr
  return mem.insert addr (Function.update rec op.field (regs op.src))

def changes (regs : Registers) (mem : Storage) : List Put → Option Storage
  | [] => some mem
  | op::ops => do let m ← change regs op mem; changes regs m ops

def state (code : List Put) (pc : Fin (code.length+1)) (regs : Registers) (mem : Storage) :
    (machine code).State := ⟨pc,regs,mem⟩

theorem change_step (code : List Put) (n : ℕ) (hn : n < code.length) (reg : Registers)
    (mem done_ : Storage) (h : change reg code[n] mem = some done_) :
    (machine code).step (state code ⟨n,by omega⟩ reg mem) = some (state code ⟨n+1,by omega⟩ reg done_) := by
  cases hr : reg code[n].dest with
  | nil => simp [change,hr] at h
  | scalar x => simp [change,hr] at h
  | ptr a =>
    cases hm : mem.lookup a with
    | none => simp [change,hr,hm] at h
    | some v =>
      simp [change,hr,hm] at h
      subst done_
      simp [PointerMachine.step,state,machine,hn,hr,hm]

/-- Input registration is explicit. Starting from any program suffix which
has valid writable records, the exact execution terminates at its final label
and leaves the supplied register file intact. -/
theorem suffix_execution (code : List Put) (reg : Registers) (pre ops : List Put) (eq : pre++ops = code)
    (mem done_ : Storage) (h : changes reg mem ops = some done_) :
    ∃ run : (machine code).Call
      (state code ⟨pre.length,by rw [←eq]; simp⟩ reg mem)
      (state code ⟨code.length,by omega⟩ reg done_), run.time = ops.length := by
  induction ops generalizing pre mem with
  | nil =>
    have hp : pre = code := by simpa using eq
    subst pre
    have hd : mem = done_ := Option.some.inj h
    subst done_
    let s := state code ⟨code.length,by omega⟩ reg mem
    exact ⟨⟨[],[s],.refl s,by simp [state,machine]⟩,rfl⟩
  | cons op ops ih =>
    cases hm : change reg op mem with
    | none => simp [changes,hm] at h
    | some m =>
      have sub : changes reg m ops = some done_ := by simpa [changes,hm] using h
      have seq : (pre++[op])++ops = code := by simpa [List.append_assoc] using eq
      obtain ⟨run,ht⟩ := ih (pre++[op]) seq m sub
      have len : pre.length < code.length := by rw [← eq]; simp
      have idx : code[pre.length] = op := by simp [← eq]
      have step := change_step code pre.length len reg mem m (by rw [idx]; exact hm)
      let s := state code ⟨pre.length,by omega⟩ reg mem
      let t := state code ⟨(pre++[op]).length,by rw [← seq]; simp⟩ reg m
      have e : (machine code).step s = some t := by simpa [s,t] using step
      let full : (machine code).Call s (state code ⟨code.length,by omega⟩ reg done_) :=
        ⟨s.pc::run.instructions,s::run.states,.stepL ⟨rfl,e⟩ run.exec,run.halted⟩
      exact ⟨full,by change run.instructions.length+1 = ops.length+1; exact congrArg Nat.succ ht⟩

theorem execution (code : List Put) (reg : Registers) (mem done_ : Storage)
    (h : changes reg mem code = some done_) :
    ∃ run : (machine code).Call (state code 0 reg mem)
      (state code ⟨code.length,by omega⟩ reg done_), run.time = code.length :=
  suffix_execution code reg [] code rfl mem done_ h

/-- Install four child slots at a parent in register 0. Registers 1 through
4 contain children or null for the unused suffix. Each present child then
gets its parent field. The arity occurs in finite program text. -/
def familyCode (arity : Fin 3) : List Put :=
  [⟨0,3,1⟩,⟨0,4,2⟩,⟨0,5,3⟩,⟨0,6,4⟩] ++
    ([⟨1,2,0⟩,⟨2,2,0⟩,⟨3,2,0⟩,⟨4,2,0⟩] : List Put).take (arity.val+2)

/-- Bounded standalone kernel for the common internal horizontal splice of
two new parents between two existing neighbors. Registers 0–3 are the left
neighbor, first new node, second new node, and right neighbor. -/
def linkTwo : List Put := [⟨0,1,1⟩,⟨1,0,0⟩,⟨1,1,2⟩,⟨2,0,1⟩,⟨2,1,3⟩,⟨3,0,2⟩]

theorem family_time (n : Fin 3) (reg : Registers) (mem done_ : Storage)
    (h : changes reg mem (familyCode n) = some done_) :
    ∃ run : (machine (familyCode n)).Call (state (familyCode n) 0 reg mem)
      (state (familyCode n) ⟨(familyCode n).length,by omega⟩ reg done_), run.time = n.val+6 := by
  obtain ⟨r,hr⟩ := execution _ _ _ _ h
  exact ⟨r,hr.trans (by simp [familyCode]; omega)⟩

end DCH.FingerTree.Code
