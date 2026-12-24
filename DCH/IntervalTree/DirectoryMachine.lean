module

public import DCH.IntervalTree.AddressQuery
public import DCH.FingerTree.ReadProgram
public import DCH.Machine.Routine
import Mathlib.Tactic

/-! A bounded-record implementation of one multiway routing page.
Finite probes and decoded separators use homogeneous coordinates. A missing upper bound
uses the null word and follows the rightmost branch at every fork. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed.DirectoryMachine

open PointerMachine FingerTree.ReadCode Block Cslib.Algorithms.Lean Sentinels
open scoped Classical

/-- A numerator and a strictly positive denominator. No division is
needed to compare these pairs on the pointer machine. -/
structure Ratio where
  num : ℝ
  den : ℝ
  positive : 0 < den

def Ratio.value (a : Ratio) := a.num / a.den

def Ratio.scalar (t : ℝ) : Ratio := ⟨t, 1, zero_lt_one⟩

/-- The right-contact parameter of two lines with distinct ordered slopes. -/
def Ratio.contact (p q : Point) (h : p.1 < q.1) : Ratio :=
  ⟨q.2 - p.2, q.1 - p.1, sub_pos.mpr h⟩

def probeValue : Option Ratio → WithTop ℝ
  | none => ⊤
  | some q => ↑q.value

@[simp] theorem scalar_value (t : ℝ) : probeValue (some (.scalar t)) = ↑t := by
  simp [probeValue, Ratio.value, Ratio.scalar]

theorem contact_value (p q : Point) (h : p.1 < q.1) :
    probeValue (some (.contact p q h)) = IntervalTree.value q (some p) := by
  simp [probeValue, Ratio.value, Ratio.contact, IntervalTree.value, Parametric.lineBound,
    edgeSlope, h]

/-- Leaves contain a null discriminator and a child handle. Forks contain
the separator numerator and denominator followed by two links. -/
def row (key den left right : Word) : Fin 4 → Word :=
  fun i => match i.val with
    | 0 => key
    | 1 => den
    | 2 => left
    | _ => right

inductive Stored {α : Type*} (handle : Child α → ℕ) (heap : Heap 4) :
    Directory α → ℕ → Prop
  | tip {v a} (cell : heap.lookup a = some (row .nil .nil (.ptr (handle v)) .nil)) :
      Stored handle heap (.tip v) a
  | fork {lo hi k l r a b c} (cut : Ratio) (value : cut.value = decode k)
      (cell : heap.lookup a = some (row (.scalar cut.num) (.scalar cut.den) (.ptr b) (.ptr c)))
      (left : Stored handle heap l b) (right : Stored handle heap r c) :
      Stored handle heap (.fork lo hi k l r) a

theorem Stored.mono {α : Type*} {handle : Child α → ℕ} {heap heap' : Heap 4}
    (kept : ∀ i r, heap.lookup i = some r → heap'.lookup i = some r)
    {d a} (old : Stored handle heap d a) : Stored handle heap' d a := by
  induction old with
  | tip cell => exact .tip (kept _ _ cell)
  | fork cut value cell _ _ il ir => exact .fork cut value (kept _ _ cell) il ir

/-- The terminal child and the number of directory records on its route. -/
def selectChild {α : Type*} (x : WithTop ℝ) (d : Directory α) : TimeM ℕ (Child α) :=
  branch (fun k => decide (x < ↑k)) (fun c => ⟨c,1⟩) d

theorem branch_select {α β : Type*} (x : WithTop ℝ) (cont : Child α → TimeM ℕ β) (d : Directory α) :
    let selected := selectChild x d
    let result := branch (fun k => decide (x < ↑k)) cont d
    result.ret = (cont selected.ret).ret ∧
      result.time + 1 = selected.time + (cont selected.ret).time := by
  induction d with
  | tip _ => exact ⟨rfl,Nat.add_comm ..⟩
  | fork lo hi k l r il ir =>
    by_cases h : x < ↑(decode k) <;>
      simp only [selectChild,branch,decide_eq_true_eq,h,↓reduceIte] at *
    · exact ⟨il.1,by omega⟩
    · exact ⟨ir.1,by omega⟩

theorem select_height {α : Type*} (x : WithTop ℝ) (d : Directory α) :
    (selectChild x d).time ≤ d.page.height + 1 := by
  induction d with
  | tip _ => exact le_rfl
  | fork _ _ k _ _ il ir =>
    by_cases h : x < ↑(decode k) <;>
      simp only [selectChild,branch,Directory.page,Page.height,decide_eq_true_eq,h,
        ↓reduceIte] at * <;> omega


/-- Registers zero through three hold the cursor, probe numerator,
probe denominator and null. Registers four and five are scratch. -/
def program : Routine 6 4 where
  labels := 11
  first := 0
  code i := match i.val with
    | 0 => .read 0 0 4 1
    | 1 => .equal 4 3 8 2
    | 2 => .equal 1 3 7 3
    | 3 => .read 0 1 5 4
    | 4 => .arithmetic .mul 1 5 5 5
    | 5 => .arithmetic .mul 2 4 4 6
    | 6 => .less 5 4 9 7
    | 7 => .read 0 3 0 0
    | 8 => .read 0 2 0 10
    | 9 => .read 0 2 0 0
    | _ => .halt

abbrev state (pc : Fin 11) (reg : Registers 6) (heap : Heap 4) : program.machine.State :=
  ⟨pc, reg, heap⟩

def Probe (x : Option Ratio) (r : Registers 6) := r 3 = .nil ∧
  match x with
  | none => r 1 = .nil
  | some q => r 1 = .scalar q.num ∧ r 2 = .scalar q.den

private theorem Probe.keep {x r} (h : Probe x r) (j : Fin 6)
    (scratch : j = 0 ∨ 4 ≤ j.val) (w : Word) : Probe x (Function.update r j w) := by
  have n1 : (1 : Fin 6) ≠ j := by omega
  have n2 : (2 : Fin 6) ≠ j := by omega
  have n3 : (3 : Fin 6) ≠ j := by omega
  cases x <;> simpa only [Probe, Function.update_of_ne n1, Function.update_of_ne n2,
    Function.update_of_ne n3] using h

private abbrev segment (h : Heap 4) (pc : Fin 11) (r : Registers 6) (endPC : Fin 11)
    (u : Registers 6) (n : ℕ) := Walk program.machine (state pc r h) (state endPC u h) n

private theorem single {h pc r endPC u} (st : program.machine.step (state pc r h) =
    some (state endPC u h)) : segment h pc r endPC u 1 := .next st rfl (.refl _)

private theorem fork_step {heap : Heap 4} {addr b c : ℕ} (cut : Ratio)
    (cell : heap.lookup addr = some (row (.scalar cut.num) (.scalar cut.den) (.ptr b) (.ptr c)))
    (x : Option Ratio) (reg : Registers 6) (cursor : reg 0 = .ptr addr) (args : Probe x reg) :
    ∃ u, segment heap 0 reg 0 u 8 ∧ Probe x u ∧
      u 0 = .ptr (if probeValue x < ↑cut.value then b else c) := by
  let a := Function.update reg 4 (.scalar cut.num)
  have w0 : segment heap 0 reg 1 a 1 := single (by
    simp [state,program,Routine.machine,PointerMachine.step,cursor,cell,row,a])
  have w1 : segment heap 1 a 2 a 1 := single (by
    simp [state,program,Routine.machine,PointerMachine.step,a,args.1])
  have prefixWalk := w0.then_ w1
  cases x with
  | none =>
    let u := Function.update a 0 (.ptr c)
    have w2 : segment heap 2 a 7 a 1 := single (by
      simp [state,program,Routine.machine,PointerMachine.step,a,args.1,(show reg 1 = .nil from args.2)])
    have w7 : segment heap 7 a 0 u 1 := single (by
      simp [state,program,Routine.machine,PointerMachine.step,a,cursor,cell,row,u])
    exact ⟨u,((prefixWalk.then_ w2).then_ w7).weaken (by decide),
      (args.keep _ (.inr (by decide)) _).keep _ (.inl rfl) _,by simp [probeValue,u]⟩
  | some q =>
    obtain ⟨null,num,den⟩ := args
    let d := Function.update a 5 (.scalar cut.den)
    let e := Function.update d 5 (.scalar (q.num * cut.den))
    let f := Function.update e 4 (.scalar (q.den * cut.num))
    have w2 : segment heap 2 a 3 a 1 := single (by
      simp [state,program,Routine.machine,PointerMachine.step,a,null,num])
    have w3 : segment heap 3 a 4 d 1 := single (by
      simp [state,program,Routine.machine,PointerMachine.step,d,a,cursor,cell,row])
    have w4 : segment heap 4 d 5 e 1 := single (by
      simp [state,program,Routine.machine,PointerMachine.step,e,d,a,num,Arithmetic.eval])
    have w5 : segment heap 5 e 6 f 1 := single (by
      simp [state,program,Routine.machine,PointerMachine.step,f,e,d,a,den,Arithmetic.eval])
    have path := (((prefixWalk.then_ w2).then_ w3).then_ w4).then_ w5
    have same : Probe (some q) f := by simp [Probe,f,e,d,a,null,num,den]
    have eq : q.value < cut.value ↔ q.num * cut.den < q.den * cut.num := by
      simpa only [Ratio.value,mul_comm q.den cut.num] using div_lt_div_iff₀ q.positive cut.positive
    by_cases smaller : q.value < cut.value
    · let u := Function.update f 0 (.ptr b)
      have w6 : segment heap 6 f 9 f 1 := single (by
        simp [state,program,Routine.machine,PointerMachine.step,f,e,eq.mp smaller])
      have w9 : segment heap 9 f 0 u 1 := single (by
        simp [state,program,Routine.machine,PointerMachine.step,f,e,d,a,cursor,cell,row,u])
      exact ⟨u,(path.then_ w6).then_ w9,same.keep _ (.inl rfl) _,by simp [u,probeValue,smaller]⟩
    · let u := Function.update f 0 (.ptr c)
      have w6 : segment heap 6 f 7 f 1 := single (by
        simp [state,program,Routine.machine,PointerMachine.step,f,e,mt eq.mpr smaller])
      have w7 : segment heap 7 f 0 u 1 := single (by
        simp [state,program,Routine.machine,PointerMachine.step,f,e,d,a,cursor,cell,row,u])
      exact ⟨u,(path.then_ w6).then_ w7,same.keep _ (.inl rfl) _,by simp [u,probeValue,smaller]⟩

private theorem execute {α : Type*} {handle : Child α → ℕ} {heap : Heap 4}
    {d : Directory α} {addr : ℕ} (rep : Stored handle heap d addr) (x : Option Ratio)
    (reg : Registers 6) (cursor : reg 0 = .ptr addr) (args : Probe x reg) :
    ∃ fin, segment heap 0 reg 10 fin (8 * (selectChild (probeValue x) d).time) ∧
      fin 0 = .ptr (handle (selectChild (probeValue x) d).ret) ∧ Probe x fin := by
  induction rep generalizing reg with
  | @tip v addr cell =>
    let a := Function.update reg 4 .nil
    let u := Function.update a 0 (.ptr (handle v))
    have w0 : segment heap 0 reg 1 a 1 := single (by
      simp [state,program,Routine.machine,PointerMachine.step,cursor,cell,row,a])
    have w1 : segment heap 1 a 8 a 1 := single (by
      simp [state,program,Routine.machine,PointerMachine.step,a,args.1])
    have w8 : segment heap 8 a 10 u 1 := single (by
      simp [state,program,Routine.machine,PointerMachine.step,a,u,cursor,cell,row])
    exact ⟨u,((w0.then_ w1).then_ w8).weaken (by change 3 ≤ 8; decide),by simp [u,selectChild,branch],
      (args.keep _ (.inr (by decide)) _).keep _ (.inl rfl) _⟩
  | @fork lo hi k l r a b c cut value cell _ _ il ir =>
    obtain ⟨u,first,stable,ptr⟩ := fork_step cut cell x reg cursor args
    rw [value] at ptr
    by_cases h : probeValue x < ↑(decode k)
    · obtain ⟨v,rest,out,probe⟩ := il u (by simpa [h] using ptr) stable
      exact ⟨v,by simpa [segment,selectChild,branch,h,Nat.mul_add] using first.then_ rest,
        by simpa [selectChild,branch,h] using out,probe⟩
    · obtain ⟨v,rest,out,probe⟩ := ir u (by simpa [h] using ptr) stable
      exact ⟨v,by simpa [segment,selectChild,branch,h,Nat.mul_add] using first.then_ rest,
        by simpa [selectChild,branch,h] using out,probe⟩

private theorem readTrace {M : PointerMachine} {s t : M.State} {k : ℕ} (w : Walk M s t k) :
    FingerTree.Code.Flow.Trace M s t k s.heap.keys.card := by
  induction w with
  | refl => exact .refl _
  | next st same _ ih => simpa only [same,max_self] using FingerTree.Code.Flow.Trace.step st ih
  | weaken _ le ih => exact ih.weaken le le_rfl

theorem lookup_runs {α : Type*} {handle : Child α → ℕ} {s : PointerMachine.Store 6 4}
    {d : Directory α} {addr : ℕ} (rep : Stored handle s.heap d addr) (x : Option Ratio)
    (cursor : s.reg 0 = .ptr addr) (args : Probe x s.reg) :
    ∃ u, program.Runs s u (8 * (selectChild (probeValue x) d).time) s.size ∧
      u.heap = s.heap ∧ u.reg 0 = .ptr (handle (selectChild (probeValue x) d).ret) ∧ Probe x u.reg := by
  obtain ⟨fin,w,out,kept⟩ := execute rep x s.reg cursor args
  exact ⟨⟨fin,s.heap⟩, ⟨(10 : Fin 11),rfl,readTrace w⟩, rfl,out,kept⟩

/-- The returned child is the one used by the vertical and contact query
continuations. Every intermediate heap equals the caller's heap. -/
theorem lookup_call {α : Type*} {handle : Child α → ℕ} {heap : Heap 4}
    {d : Directory α} {addr : ℕ} (rep : Stored handle heap d addr) (x : Option Ratio)
    (reg : Registers 6) (cursor : reg 0 = .ptr addr) (args : Probe x reg) :
    ∃ fin, ∃ call : program.machine.Call (state 0 reg heap) (state 10 fin heap),
      fin 0 = .ptr (handle (selectChild (probeValue x) d).ret) ∧ Probe x fin ∧
      call.time ≤ 8 * (selectChild (probeValue x) d).time ∧ ∀ s ∈ call.states, s.heap = heap := by
  obtain ⟨fin,w,out,stable⟩ := execute rep x reg cursor args
  obtain ⟨call,time,heaps⟩ := w.call rfl
  exact ⟨fin,call,out,stable,time,heaps⟩

end DCH.IntervalTree.BTree.Addressed.DirectoryMachine
