module

public import DCH.FingerTree.KeyFields
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! Linked basic blocks for heap rewrites. Each block contains primitive
reads, writes, allocations and releases, then a branch to the next block.
The compiler accounts for every transient heap and supports fixed loops. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code.Flow
open PointerMachine

inductive Jump (B : Type)
  | stop
  | go (b : B)
  | equal (x y : Fin 10) (yes no : B)
  | less (x y : Fin 10) (yes no : B)

structure Block (B : Type) where
  ops : List Op
  jump : Jump B

variable {B : Type} [Fintype B] (blocks : B → Block B)
abbrev Pos := (b : B) × Fin ((blocks b).ops.length+1)
abbrev Label := Fin (Fintype.card (Pos blocks))

def label (b : B) (i : Fin ((blocks b).ops.length+1)) : Label blocks :=
  Fintype.equivFin (Pos blocks) ⟨b,i⟩
def entry (b : B) := label blocks b 0
def finish (b : B) := label blocks b ⟨(blocks b).ops.length,by omega⟩

def Jump.instr (j : Jump B) : Instruction (Fin 10) (Fin 9) (Label blocks) :=
  match j with
  | .stop => .halt
  | .go b => .equal 0 0 (entry blocks b) (entry blocks b)
  | .equal x y a b => .equal x y (entry blocks a) (entry blocks b)

  | .less x y a b => .less x y (entry blocks a) (entry blocks b)

def Jump.target (j : Jump B) (m : Memory) : Option B :=
  match j with
  | .stop => none
  | .go b => some b
  | .equal x y a b => some (if m.regs x = m.regs y then a else b)

  | .less x y a b => do
    let .scalar u := m.regs x | none
    let .scalar v := m.regs y | none
    return if u < v then a else b

def codeAt (p : Pos blocks) : Instruction (Fin 10) (Fin 9) (Label blocks) :=
  if h : p.2.val < (blocks p.1).ops.length then
    (blocks p.1).ops[p.2.val].instr (label blocks p.1 ⟨p.2.val+1,by omega⟩)
  else (blocks p.1).jump.instr blocks

def instruction (pc : Label blocks) := codeAt blocks ((Fintype.equivFin (Pos blocks)).symm pc)

abbrev machine := withCode (instruction blocks)

def state (p : Label blocks) (m : Memory) : (machine blocks).State := ⟨p,m.regs,m.heap⟩

theorem printed (b : B) (i : Fin ((blocks b).ops.length+1)) :
    instruction blocks (label blocks b i) = codeAt blocks ⟨b,i⟩ := by
  unfold instruction label
  rw [Equiv.symm_apply_apply]

/-- A segment with an instruction bound and a peak for all visited heaps. -/
inductive Trace (M : PointerMachine) : M.State → M.State → ℕ → ℕ → Prop
  | refl (s : M.State) : Trace M s s 0 s.heap.keys.card
  | step {s t u time space} (step : M.step s = some t) (sub : Trace M t u time space) :
      Trace M s u (time+1) (max s.heap.keys.card space)
  | weaken {s t k n p q} (run : Trace M s t k p) (time : k ≤ n) (space : p ≤ q) : Trace M s t n q

theorem Trace.then_ {M : PointerMachine} {s t u : M.State} {a b p q} (first : Trace M s t a p)
    (tail : Trace M t u b q) : Trace M s u (a+b) (max p q) := by
  induction first with
  | refl => simpa using tail.weaken le_rfl (le_max_right ..)
  | step st _ ih => simpa [Nat.succ_add,max_assoc] using Trace.step st (ih tail)
  | weaken _ ht hp ih => exact (ih tail).weaken (Nat.add_le_add_right ht _) (max_le_max_right _ hp)

theorem Trace.call {M : PointerMachine} {s t : M.State} {k p} (run : Trace M s t k p)
    (halt : M.code t.pc = .halt) : ∃ c : M.Call s t, c.time ≤ k ∧ c.space ≤ p := by
  suffices ∃ c : M.Call s t, c.time ≤ k ∧ ∀ x ∈ c.states, x.heap.keys.card ≤ p by
    obtain ⟨c,ht,hp⟩ := this
    exact ⟨c,ht,peak_le c.states _ 0 (Nat.zero_le _) hp⟩
  induction run with
  | refl s => exact ⟨⟨[],[s],.refl s,halt⟩,le_rfl,by simp⟩
  | @step s t u k p he _ ih =>
    obtain ⟨c,ht,hp⟩ := ih halt
    refine ⟨⟨s.pc::c.instructions,s::c.states,.stepL ⟨rfl,he⟩ c.exec,c.halted⟩,Nat.succ_le_succ ht,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact le_max_left ..
    · exact (hp v hv).trans (le_max_right ..)
  | weaken _ ht hp ih =>
    obtain ⟨c,a,b⟩ := ih halt
    exact ⟨c,a.trans ht,fun v hv => (b v hv).trans hp⟩

theorem suffix (b : B) (pre rest : List Op) (eq : pre++rest = (blocks b).ops) (m n : Memory)
    (run : runOps m rest = some n) :
    Trace (machine blocks) (state blocks (label blocks b ⟨pre.length,by rw [←eq]; simp⟩) m)
      (state blocks (finish blocks b) n) rest.length (m.heap.keys.card+(rest.map Op.allocations).sum) := by
  induction rest generalizing pre m with
  | nil =>
    have hp : pre = (blocks b).ops := by simpa using eq
    have hm : m = n := Option.some.inj run
    subst pre m
    simpa [finish,state] using Trace.refl (state blocks (finish blocks b) n)
  | cons op ops ih =>
    cases hop : op.apply m with
    | none => simp [runOps,hop] at run
    | some u =>
      have sub : runOps u ops = some n := by simpa [runOps,hop] using run
      have seq : (pre++[op])++ops = (blocks b).ops := by simpa [List.append_assoc] using eq
      have len : pre.length < (blocks b).ops.length := by rw [←eq]; simp
      have idx : (blocks b).ops[pre.length] = op := by simp [←eq]
      have seg := ih (pre++[op]) seq u sub
      let start := state blocks (label blocks b ⟨pre.length,by omega⟩) m
      let next := state blocks (label blocks b ⟨(pre++[op]).length,by rw [←seq]; simp⟩) u
      have he : (machine blocks).step start = some next := by
        apply step_instruction (code := instruction blocks) op _ m u hop
        rw [printed]
        simp [codeAt,len,idx]
      have h := Trace.step he seg
      refine h.weaken le_rfl (max_le ?_ ?_)
      · exact Nat.le_add_right _ _
      · have hs := apply_space op m u hop
        simp only [List.map_cons,List.sum_cons]
        omega

theorem branch (b dst : B) (m : Memory) (target : (blocks b).jump.target m = some dst) :
    (machine blocks).step (state blocks (finish blocks b) m) = some (state blocks (entry blocks dst) m) := by
  have op : instruction blocks (finish blocks b) = (blocks b).jump.instr blocks := by
    rw [finish,printed]; simp [codeAt]
  change (withCode (instruction blocks)).step ⟨finish blocks b,m.regs,m.heap⟩ = _
  cases he : (blocks b).jump with
  | stop => simp [he,Jump.target] at target
  | go c =>
    simp [he,Jump.target] at target
    subst dst
    simp [PointerMachine.step,withCode,op,he,Jump.instr,state]
  | equal x y l r =>
    by_cases h : m.regs x = m.regs y <;> simp [he,Jump.target,h] at target <;> subst dst
    all_goals simp [PointerMachine.step,withCode,op,he,Jump.instr,state,h]
  | less x y l r =>
    cases hx : m.regs x <;> cases hy : m.regs y <;> simp [he,Jump.target,hx,hy] at target
    subst dst
    split_ifs <;> simp_all [PointerMachine.step,withCode,Jump.instr,state]

theorem block {b dst : B} {m n : Memory} (run : runOps m (blocks b).ops = some n)
    (target : (blocks b).jump.target n = some dst) :
    Trace (machine blocks) (state blocks (entry blocks b) m) (state blocks (entry blocks dst) n)
      ((blocks b).ops.length+1) (m.heap.keys.card+((blocks b).ops.map Op.allocations).sum) := by
  let s := state blocks (entry blocks dst) n
  have first := suffix blocks b [] _ rfl _ _ run
  have last := Trace.step (branch blocks b dst n target) (Trace.refl s)
  have h := first.then_ last
  have atEnd {M : PointerMachine} {s t : M.State} {k p} (w : Trace M s t k p) : t.heap.keys.card ≤ p := by
    induction w with
    | refl => rfl
    | step _ _ ih => exact ih.trans (le_max_right ..)
    | weaken _ _ hp ih => exact ih.trans hp
  refine h.weaken le_rfl (max_le le_rfl ?_)
  change max n.heap.keys.card n.heap.keys.card ≤ _
  rw [max_self]
  exact atEnd first

theorem halt {b : B} (ops : (blocks b).ops = []) (stop : (blocks b).jump = .stop) (m : Memory) :
    (machine blocks).code (state blocks (entry blocks b) m).pc = .halt := by
  change instruction blocks (label blocks b 0) = _
  rw [printed]
  simp [codeAt,ops,stop,Jump.instr]

end DCH.FingerTree.Code.Flow
