module

public import DCH.Hull
public import DCH.Lower.HullProgram
import Mathlib.Tactic

/-! Simulate the geometric pointer machine in the lower bound's algebraic RAM.
Control stores only discrete data. Scalar slots name immutable real registers,
so copying a pointer-machine word requires no arithmetic. Registers 1 and 2
are the input and output ports, 0 stays zero and 3 is comparison scratch.
This is a time simulation. It makes no claim about RAM space. -/

@[expose] public section
noncomputable section
namespace DCH.Lower.Pointer
open PointerMachine RealRAM

inductive Slot where
  | nil
  | ptr (addr : ℕ)
  | scalar (index : ℕ)
  deriving DecidableEq

structure Frame (M : PointerMachine) where
  pc : Fin M.labels
  reg : Fin M.registers → Slot
  heap : Finmap (fun _ : ℕ => Fin M.fields → Slot)
  free : ℕ

variable {M : PointerMachine}

def Frame.put (f : Frame M) (k : Fin M.labels) (d : Fin M.registers) (v : Slot) :=
  {f with pc := k, reg := Function.update f.reg d v}

def Frame.save (f : Frame M) (k : Fin M.labels) (d : Fin M.registers) :=
  {f.put k d (.scalar f.free) with free := f.free+1}

def Frame.fresh (f : Frame M) := f.heap.keys.sup Nat.succ

inductive Control (M : PointerMachine) where
  | enter (f : Frame M) (query : Bool)
  | argX (f : Frame M)
  | argY (f : Frame M)
  | exec (f : Frame M)
  | test (pred : AlgebraicTree.Test) (yes no : Frame M)
  | tag (f : Frame M)
  | outX (f : Frame M)
  | outY (f : Frame M)
  | done (f : Frame M) (bit : Bool)

def Slot.index : Slot → ℕ
  | .scalar i => i
  | _ => 0

def Slot.addr : Slot → ℕ
  | .ptr a => a
  | _ => 0

def arithmetic : PointerMachine.Arithmetic → AlgebraicTree.Arithmetic
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def instruction (P : HullProgram) (f : Frame P.machine) :
    Instruction (Fin P.machine.registers) (Fin P.machine.fields) (Fin P.machine.labels) →
      Command (Control P.machine)
  | .halt => .compute (.binary .sub (.const 2) (f.reg (P.port 0)).index) 3 (.tag f)
  | .clear d k => .advance (.exec (f.put k d .nil))
  | .constant v d k => .compute (.binary .add (.const v) 0) f.free (.exec (f.save k d))
  | .copy i d k => .advance (.exec (f.put k d (f.reg i)))
  | .arithmetic op i j d k =>
    .compute (.binary (arithmetic op) (.reg (f.reg i).index) (f.reg j).index)
      f.free (.exec (f.save k d))
  | .equal i j y n =>
    match f.reg i, f.reg j with
    | .scalar a, .scalar b =>
      .compute (.binary .sub (.reg a) b) 3 (.test .zero {f with pc := y} {f with pc := n})
    | a, b => .advance (.exec {f with pc := if a = b then y else n})
  | .less i j y n =>
    .compute (.binary .sub (.reg (f.reg j).index) (f.reg i).index) 3
      (.test .positive {f with pc := y} {f with pc := n})
  | .alloc d k =>
    .advance (.exec {f.put k d (.ptr f.fresh) with heap := f.heap.insert f.fresh (fun _ => .nil)})
  | .release i k => .advance (.exec {f with pc := k, heap := f.heap.erase (f.reg i).addr})
  | .read i l d k =>
    let row := (f.heap.lookup (f.reg i).addr).getD (fun _ => .nil)
    .advance (.exec (f.put k d (row l)))
  | .write i l j k =>
    let a := (f.reg i).addr
    let row := (f.heap.lookup a).getD (fun _ => .nil)
    .advance (.exec {f with pc := k, heap := f.heap.insert a (Function.update row l (f.reg j))})

def code (P : HullProgram) : Program (Control P.machine)
  | .exec f => instruction P f (P.machine.code f.pc)
  | .test pred y n => .branch pred 3 (.exec y) (.exec n)
  | .enter f q =>
    .compute (.binary .add (.const (if q then 2 else 0)) 0) f.free
      (.argX (f.save P.entry (P.port 0)))
  | .argX f => .copy 1 f.free (.argY (f.save P.entry (P.port 1)))
  | .argY f => .copy 2 f.free (.exec (f.save P.entry (P.port 2)))
  | .tag f => .branch .zero 3 (.outX f) (.done f false)
  | .outX f => .copy (f.reg (P.port 1)).index 1 (.outY f)
  | .outY f => .copy (f.reg (P.port 2)).index 2 (.done f true)
  | .done _ b => .halt b

def initial (P : HullProgram) : Frame P.machine := ⟨P.entry,fun _ => .nil,∅,4⟩

def program (P : HullProgram) : ExtremeProgram (Control P.machine) where
  code := code P
  initial := .done (initial P) false
  entry q c := match c with
    | .done f _ => .enter f q
    | _ => .enter (initial P) q
  argX := 1
  argY := 2
  distinct := by decide
  outX := 1
  outY := 2

inductive Holds (x : Registers) (n : ℕ) : Slot → Word → Prop where
  | nil : Holds x n .nil .nil
  | ptr (a : ℕ) : Holds x n (.ptr a) (.ptr a)
  | scalar {i : ℕ} (lo : 4 ≤ i) (hi : i < n) : Holds x n (.scalar i) (.scalar (x i))

structure HeapOK (f : Frame M) (x : Registers) (s : M.State) : Prop where
  keys : f.heap.keys = s.heap.keys
  rows : ∀ a r, s.heap.lookup a = some r →
    ∃ u, f.heap.lookup a = some u ∧ ∀ i, Holds x f.free (u i) (r i)

structure OK (f : Frame M) (x : Registers) (s : M.State) : Prop extends HeapOK f x s where
  pc : f.pc = s.pc
  regs : ∀ i, Holds x f.free (f.reg i) (s.reg i)
  zero : x 0 = 0
  low : 4 ≤ f.free

variable {f : Frame M} {x : Registers} {s : M.State}

theorem OK.change (h : OK f x s) {y : Registers} {m : ℕ} (hm : f.free ≤ m)
    (same : ∀ i, 4 ≤ i → i < f.free → y i = x i) (z : y 0 = 0) :
    OK {f with free := m} y s := by
  have lift {a b} (v : Holds x f.free a b) : Holds y m a b := by
    cases v with
    | nil => exact .nil
    | ptr => exact .ptr _
    | scalar lo hi => rw [← same _ lo hi]; exact .scalar lo (by omega)
  refine ⟨⟨h.keys,?_⟩,h.pc,fun i => lift (h.regs i),z,h.low.trans hm⟩
  intro a r hr
  obtain ⟨u,hu,hv⟩ := h.rows a r hr
  exact ⟨u,hu,fun i => lift (hv i)⟩

theorem OK.scratch (h : OK f x s) {i : ℕ} (lo : 0 < i) (hi : i < 4) (v : ℝ) :
    OK f (Function.update x i v) s :=
  h.change le_rfl (fun _ _ _ => Function.update_of_ne (by omega) ..)
    (by rw [Function.update_of_ne lo.ne, h.zero])

theorem OK.jump (h : OK f x s) (k : Fin M.labels) :
    OK {f with pc := k} x {s with pc := k} :=
  ⟨⟨h.keys,h.rows⟩,rfl,h.regs,h.zero,h.low⟩

theorem OK.put (h : OK f x s) (k : Fin M.labels) (d : Fin M.registers) {a b}
    (hv : Holds x f.free a b) :
    OK (f.put k d a) x {s with pc := k, reg := Function.update s.reg d b} := by
  refine ⟨⟨h.keys,h.rows⟩,rfl,?_,h.zero,h.low⟩
  intro i
  by_cases e : i = d
  · subst i; simpa [Frame.put] using hv
  · simpa [Frame.put,Function.update_of_ne e] using h.regs i

theorem OK.save (h : OK f x s) (k : Fin M.labels) (d : Fin M.registers) (v : ℝ) :
    OK (f.save k d) (Function.update x f.free v)
      {s with pc := k, reg := Function.update s.reg d (.scalar v)} := by
  have lo := h.low
  have hh := h.change (Nat.le_succ _) (y := Function.update x f.free v)
    (fun _ _ lt => Function.update_of_ne lt.ne ..)
    (by rw [Function.update_of_ne (by omega : 0 ≠ f.free), h.zero])
  exact hh.put k d (a := .scalar f.free) (by simpa using
    (Holds.scalar (x := Function.update x f.free v) lo (Nat.lt_succ_self _)))

theorem OK.insert (h : OK f x s) (a : ℕ) {u : Fin M.fields → Slot} {r : M.Record}
    (hr : ∀ i, Holds x f.free (u i) (r i)) :
    OK {f with heap := f.heap.insert a u} x {s with heap := s.heap.insert a r} := by
  refine ⟨⟨?_,?_⟩,h.pc,h.regs,h.zero,h.low⟩
  · ext b
    have hb := Finset.ext_iff.mp h.keys b
    simp only [Finmap.mem_keys] at hb
    simp only [Finmap.mem_keys,Finmap.mem_insert,hb]
  · intro b v hv
    by_cases e : b = a
    · subst b; rw [Finmap.lookup_insert] at hv
      cases hv
      exact ⟨u,Finmap.lookup_insert _,hr⟩
    · rw [Finmap.lookup_insert_of_ne _ e] at hv
      obtain ⟨w,hw,good⟩ := h.rows b v hv
      exact ⟨w,(Finmap.lookup_insert_of_ne _ e).trans hw,good⟩

theorem OK.erase (h : OK f x s) (a : ℕ) :
    OK {f with heap := f.heap.erase a} x {s with heap := s.heap.erase a} := by
  refine ⟨⟨by simp [Finmap.keys_erase,h.keys],?_⟩,h.pc,h.regs,h.zero,h.low⟩
  intro b v hv
  by_cases e : b = a
  · subst b; simp at hv
  rw [Finmap.lookup_erase_ne e] at hv
  obtain ⟨w,hw,good⟩ := h.rows b v hv
  exact ⟨w,(Finmap.lookup_erase_ne e).trans hw,good⟩

end DCH.Lower.Pointer
