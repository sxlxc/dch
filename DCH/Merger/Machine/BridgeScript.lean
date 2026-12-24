module

public import DCH.Machine.Loop
public import DCH.Machine.Expression
public import DCH.Merger.Machine.PhysicalChain

/-! Finite register-and-record code for the short bridge search. The
straight-line and branching fragments compile to pointer instructions,
with an explicit bound per execution and no temporary heap allocation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code.Flow
open scoped Classical

inductive Atom (R F : ℕ) where
  | assignment (a : Assignment R)
  | read (base : Fin R) (field : Fin F) (dst : Fin R)
  | write (base : Fin R) (field : Fin F) (src : Fin R)

def Atom.exec : Atom R F → Store R F → Option (Store R F)
  | .assignment a,s => a.eval s
  | .read base field dst,s => do
      let .ptr i := s.reg base | none
      let row ← s.heap.lookup i
      return s.put dst (row field)
  | .write base field src,s => do
      let .ptr i := s.reg base | none
      let row ← s.heap.lookup i
      return {s with heap:=s.heap.insert i (Function.update row field (s.reg src))}

def Atom.code (a : Atom R F) : Routine R F :=
  ⟨2,0,fun l => if l=0 then match a with
    | .assignment k => k.instr 1
    | .read b f d => .read b f d 1
    | .write b f v => .write b f v 1
  else .halt⟩

theorem Atom.sound {a : Atom R F} {s t : Store R F} (ok : a.exec s=some t) :
    a.code.Runs s t 1 s.size ∧ t.size=s.size := by
  cases a with
  | assignment k => exact ⟨Assignment.runs ok,congrArg (fun h => h.keys.card) (Assignment.eval_heap ok)⟩
  | read b f d =>
    cases e : s.reg b <;> simp [exec,e] at ok
    rename_i i
    cases lk : s.heap.lookup i <;> simp [lk] at ok
    rename_i row
    subst t
    let P := (Atom.read b f d).code
    have one : P.machine.step (P.state P.first s)=some (P.state (1 : Fin 2) (s.put d (row f))) := by
      simp [P,code,Routine.state,Routine.machine,PointerMachine.step,e,lk,Store.put]
    exact ⟨⟨(1 : Fin 2),rfl,(Trace.step one (Trace.refl _)).weaken le_rfl (by simp [Routine.state,Store.size,Store.put])⟩,rfl⟩
  | write b f v =>
    cases e : s.reg b <;> simp [exec,e] at ok
    rename_i i
    cases lk : s.heap.lookup i <;> simp [lk] at ok
    rename_i row
    subst t
    let P := (Atom.write b f v).code
    let out : Store R F := {s with heap:=s.heap.insert i (Function.update row f (s.reg v))}
    have key := Finmap.mem_of_lookup_eq_some lk
    have size : (s.heap.insert i (Function.update row f (s.reg v))).keys.card=s.size := by
      apply congrArg Finset.card
      ext k
      simp [Finmap.mem_keys,Finmap.mem_insert]
      grind
    have one : P.machine.step (P.state P.first s)=some (P.state (1 : Fin 2) out) := by
      simp [P,code,Routine.state,Routine.machine,PointerMachine.step,e,lk,out]
    exact ⟨⟨(1 : Fin 2),rfl,(Trace.step one (Trace.refl _)).weaken le_rfl (by simp [Routine.state,out,size,Store.size])⟩,size⟩

inductive Script (R F : ℕ) where
  | skip
  | atom (a : Atom R F)
  | seq (a b : Script R F)
  | branch (test : Comparison R) (a b : Script R F)

def Script.exec : Script R F → Store R F → Option (Store R F)
  | .skip,s => some s
  | .atom a,s => a.exec s
  | .seq a b,s => (a.exec s).bind b.exec
  | .branch c a b,s => (c.target s).bind (fun t => if t then a.exec s else b.exec s)

def Script.code (reg : Fin R) : Script R F → Routine R F
  | .skip => .skip R F
  | .atom a => a.code
  | .seq a b => .seq reg (a.code reg) (b.code reg)
  | .branch c a b => .branch c (a.code reg) (b.code reg)

def Script.cost : Script R F → ℕ
  | .skip => 0
  | .atom _ => 1
  | .seq a b => a.cost+1+b.cost
  | .branch _ a b => max a.cost b.cost+1

theorem Script.sound (P : Script R F) (reg : Fin R) {s t : Store R F} (ok : P.exec s=some t) :
    (P.code reg).Runs s t P.cost s.size ∧ t.size=s.size := by
  induction P generalizing s t with
  | skip => exact ⟨Option.some.inj ok ▸ Routine.skip_runs _,congrArg Store.size (Option.some.inj ok).symm⟩
  | atom a => exact a.sound ok
  | seq a b ia ib =>
    obtain ⟨u,l,r⟩ := Option.bind_eq_some_iff.mp ok
    have ⟨first,size⟩ := ia l
    have ⟨second,size'⟩ := ib r
    exact ⟨by simpa only [code,cost,size,max_self] using Routine.seq_runs reg first second,size'.trans size⟩
  | branch c a b ia ib =>
    obtain ⟨yes,test,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases yes with
    | true =>
      obtain ⟨first,sz⟩ := ia ok
      obtain ⟨l,h,w⟩ := Routine.branch_runs (Q:=b.code reg) test first
      exact ⟨⟨l,h,w.weaken (by change a.cost+1≤max a.cost b.cost+1;omega) (max_self _).le⟩,sz⟩
    | false =>
      obtain ⟨last,sz⟩ := ib ok
      obtain ⟨l,h,w⟩ := Routine.branch_runs (P:=a.code reg) test last
      exact ⟨⟨l,h,w.weaken (by change b.cost+1≤max a.cost b.cost+1;omega) (max_self _).le⟩,sz⟩

def ops : List (Atom R F)→Script R F
  | [] => .skip
  | x::xs => .seq (.atom x) (ops xs)

def assign (a : Assignment R) : Script R F := .atom (.assignment a)
def load (b : Fin R) (f : Fin F) (d : Fin R) : Script R F := .atom (.read b f d)
def set (d : Fin R) (n : ℝ) : Script R F := assign (.constant n d)

end DCH.Merger.Physical.BridgeCode
