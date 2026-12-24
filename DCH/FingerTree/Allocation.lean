module

public import DCH.FingerTree.Kernels
import Mathlib.Tactic

/-! Straight-line pointer programs for allocating a parent, writing its family,
and releasing discarded nodes. Every intermediate heap is included in the
space bound of the real machine call. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code
open PointerMachine

inductive Op
  | arithmetic (op : Arithmetic) (x y dst : Fin 10)
  | put (p : Put)
  | copy (src dst : Fin 10)
  | clear (dst : Fin 10)
  | read (src : Fin 10) (field : Fin 9) (dst : Fin 10)
  | allocate (dst : Fin 10)
  | release (src : Fin 10)

def Op.instr {Label : Type} (k : Label) : Op → Instruction (Fin 10) (Fin 9) Label
  | .arithmetic op x y d => .arithmetic op x y d k
  | .put p => .write p.dest p.field p.src k
  | .copy s d => .copy s d k
  | .clear d => .clear d k
  | .read a j d => .read a j d k
  | .allocate d => .alloc d k
  | .release s => .release s k

abbrev program (ops : List Op) : PointerMachine where
  registers := 10
  fields := 9
  labels := ops.length+1
  code := fun pc => if h : pc.val < ops.length then ops[pc.val].instr ⟨pc.val+1,by omega⟩ else .halt

structure Memory where
  regs : Registers
  heap : Storage

def Memory.atPC (m : Memory) (ops : List Op) (pc : Fin (ops.length+1)) : (program ops).State :=
  ⟨pc,m.regs,m.heap⟩

def Memory.fresh (m : Memory) := m.heap.keys.sup Nat.succ

def Op.apply (m : Memory) : Op → Option Memory
  | .arithmetic op x y d => do
    let .scalar a := m.regs x | none
    let .scalar b := m.regs y | none
    return {m with regs := Function.update m.regs d (.scalar (op.eval a b))}
  | .put p => (change m.regs p m.heap).map (fun h => {m with heap := h})
  | .copy s d => some {m with regs := Function.update m.regs d (m.regs s)}
  | .clear d => some {m with regs := Function.update m.regs d .nil}
  | .read a j d => do
    let .ptr addr := m.regs a | none
    let v ← m.heap.lookup addr
    return {m with regs := Function.update m.regs d (v j)}
  | .allocate r => some ⟨Function.update m.regs r (.ptr m.fresh),m.heap.insert m.fresh (fun _ => .nil)⟩
  | .release r => do
    let .ptr a := m.regs r | none
    guard (a ∈ m.heap)
    return {m with heap := m.heap.erase a}

def runOps (m : Memory) : List Op → Option Memory
  | [] => some m
  | o::os => do let n ← o.apply m; runOps n os

def Op.allocations : Op → ℕ | .allocate _ => 1 | _ => 0

theorem insertKeys (m : Storage) (a : ℕ) (v : Fin 9 → Word) :
    (m.insert a v).keys = insert a m.keys := by
  ext p
  simp [Finmap.mem_keys]

theorem apply_space (o : Op) (m n : Memory) (he : o.apply m = some n) :
    n.heap.keys.card ≤ m.heap.keys.card+o.allocations := by
  cases o with
  | arithmetic op x y d =>
    cases a : m.regs x <;> cases b : m.regs y <;> simp [Op.apply,a,b] at he
    subst n; exact le_rfl
  | copy a d | clear d =>
    simp [Op.apply] at he
    subst n
    exact le_rfl
  | read a j d =>
    cases ha : m.regs a with
    | nil => simp [Op.apply,ha] at he
    | scalar x => simp [Op.apply,ha] at he
    | ptr u =>
      cases hv : m.heap.lookup u with
      | none => simp [Op.apply,ha,hv] at he
      | some v =>
        simp [Op.apply,ha,hv] at he
        subst n
        exact le_rfl
  | allocate r =>
    simp only [Op.apply,Option.some.injEq] at he
    subst n
    exact (insertKeys ..) ▸ Finset.card_insert_le ..
  | release r =>
    cases e : m.regs r with
    | nil => simp [Op.apply,e] at he
    | scalar v => simp [Op.apply,e] at he
    | ptr a =>
      by_cases h : a ∈ m.heap
      · simp [Op.apply,e,h] at he
        subst n
        simpa [Op.allocations,Finmap.keys_erase] using Finset.card_le_card (Finset.erase_subset a m.heap.keys)
      · simp [Op.apply,e,h] at he
  | put p =>
    cases e : m.regs p.dest with
    | nil => simp [Op.apply,change,e] at he
    | scalar v => simp [Op.apply,change,e] at he
    | ptr a =>
      cases h : m.heap.lookup a with
      | none => simp [Op.apply,change,e,h] at he
      | some v =>
        simp [Op.apply,change,e,h] at he
        subst n
        rw [insertKeys,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some h)]
        exact le_rfl

abbrev withCode {N : ℕ} (code : Fin N → Instruction (Fin 10) (Fin 9) (Fin N)) : PointerMachine :=
  ⟨10,9,N,code⟩

theorem step_instruction {N : ℕ} {code : Fin N → Instruction (Fin 10) (Fin 9) (Fin N)}
    {i j : Fin N} (op : Op) (idx : code i = op.instr j) (m n : Memory) (he : op.apply m = some n) :
    (withCode code).step ⟨i,m.regs,m.heap⟩ = some ⟨j,n.regs,n.heap⟩ := by
  cases op with
  | arithmetic op x y d =>
    cases a : m.regs x <;> cases b : m.regs y <;> simp [Op.apply,a,b] at he
    subst n; simp [PointerMachine.step,withCode,idx,Op.instr,a,b]
  | copy a d | clear d =>
    simp [Op.apply] at he
    subst n
    simp [PointerMachine.step,withCode,idx,Op.instr]
  | read a j d =>
    cases ha : m.regs a with
    | nil => simp [Op.apply,ha] at he
    | scalar x => simp [Op.apply,ha] at he
    | ptr u =>
      cases hv : m.heap.lookup u with
      | none => simp [Op.apply,ha,hv] at he
      | some v =>
        simp [Op.apply,ha,hv] at he
        subst n
        simp [PointerMachine.step,withCode,idx,Op.instr,ha,hv]
  | allocate d =>
    simp [Op.apply] at he
    subst n
    simp [PointerMachine.step,withCode,idx,Op.instr,Memory.fresh,State.fresh]
  | release r =>
    cases e : m.regs r with
    | nil => simp [Op.apply,e] at he
    | scalar v => simp [Op.apply,e] at he
    | ptr a =>
      by_cases h : a ∈ m.heap
      · simp [Op.apply,e,h] at he
        subst n
        simp [PointerMachine.step,withCode,idx,Op.instr,e,h]
      · simp [Op.apply,e,h] at he
  | put p =>
    cases e : m.regs p.dest with
    | nil => simp [Op.apply,change,e] at he
    | scalar v => simp [Op.apply,change,e] at he
    | ptr a =>
      cases h : m.heap.lookup a with
      | none => simp [Op.apply,change,e,h] at he
      | some v =>
        simp [Op.apply,change,e,h] at he
        subst n
        simp [PointerMachine.step,withCode,idx,Op.instr,e,h]

theorem apply_step (ops : List Op) (i : ℕ) (hi : i < ops.length) (op : Op) (idx : ops[i] = op)
    (m n : Memory) (he : op.apply m = some n) :
    (program ops).step (m.atPC ops ⟨i,by omega⟩) = some (n.atPC ops ⟨i+1,by omega⟩) :=
  step_instruction (code := (program ops).code) op (by simp [program,hi,idx]) m n he

theorem run_suffix (ops pre rest : List Op) (eq : pre++rest = ops) (m n : Memory)
    (he : runOps m rest = some n) :
    ∃ call : (program ops).Call (m.atPC ops ⟨pre.length,by rw [←eq]; simp⟩)
      (n.atPC ops ⟨ops.length,by omega⟩), call.time = rest.length ∧
      ∀ s ∈ call.states, s.heap.keys.card ≤ m.heap.keys.card+(rest.map Op.allocations).sum := by
  induction rest generalizing pre m with
  | nil =>
    have hp : pre = ops := by simpa using eq
    subst pre
    have hm : m = n := Option.some.inj he
    subst n
    let s := m.atPC ops ⟨ops.length,by omega⟩
    exact ⟨⟨[],[s],.refl s,by simp [Memory.atPC,program]⟩,rfl,by simp [s,Memory.atPC]⟩
  | cons o os ih =>
    cases h : o.apply m with
    | none => simp [runOps,h] at he
    | some u =>
      have sub : runOps u os = some n := by simpa [runOps,h] using he
      have eq' : (pre++[o])++os = ops := by simpa [List.append_assoc] using eq
      obtain ⟨call,ht,sp⟩ := ih (pre++[o]) eq' u sub
      have lt : pre.length < ops.length := by rw [←eq]; simp
      have idx : ops[pre.length] = o := by simp [←eq]
      let s := m.atPC ops ⟨pre.length,by omega⟩
      let t := u.atPC ops ⟨(pre++[o]).length,by rw [←eq']; simp⟩
      have step : (program ops).step s = some t := by simpa [s,t] using apply_step ops _ lt o idx m u h
      refine ⟨⟨s.pc::call.instructions,s::call.states,.stepL ⟨rfl,step⟩ call.exec,call.halted⟩,
        congrArg Nat.succ ht,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.le_add_right _ _
      · have hh := sp x hx
        have hs := apply_space o m u h
        simp only [List.map_cons,List.sum_cons]
        omega

theorem peak_le {M : PointerMachine} (xs : List M.State) (k acc : ℕ) (ha : acc ≤ k)
    (hs : ∀ x ∈ xs, x.heap.keys.card ≤ k) :
    xs.foldl (fun v s => max v s.heap.keys.card) acc ≤ k := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih => exact ih _ (max_le ha (hs _ (by simp))) (fun a h => hs a (by simp [h]))

theorem run_program (ops : List Op) (m n : Memory) (he : runOps m ops = some n) :
    ∃ call : (program ops).Call (m.atPC ops 0) (n.atPC ops ⟨ops.length,by omega⟩),
      call.time = ops.length ∧ call.space ≤ m.heap.keys.card+(ops.map Op.allocations).sum := by
  obtain ⟨c,ht,hs⟩ := run_suffix ops [] ops rfl m n he
  exact ⟨c,ht,peak_le c.states _ 0 (Nat.zero_le _) hs⟩

theorem runPuts (ops : List Put) (r : Registers) (h : Storage) :
    runOps ⟨r,h⟩ (ops.map Op.put) = (changes r h ops).map (Memory.mk r) := by
  induction ops generalizing h with
  | nil => rfl
  | cons op ops ih =>
    cases he : change r op h with
    | none => simp [runOps,Op.apply,changes,he]
    | some n => simp [runOps,Op.apply,changes,he,ih]

def childrenRegs (cs : Children ℕ) : Registers := Function.update (familyRegs 0 cs) 0 .nil

theorem set_parent (cs : Children ℕ) (a : ℕ) :
    Function.update (childrenRegs cs) 0 (.ptr a) = familyRegs a cs := by
  funext i
  fin_cases i <;> rfl

theorem Memory.fresh_absent (m : Memory) : m.fresh ∉ m.heap.keys := by
  intro h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) h)

theorem buildFamily (cs : Children ℕ) (mem : Storage) (live : ∀ x ∈ cs.list, (mem.lookup x).isSome) :
    let m : Memory := ⟨childrenRegs cs,mem⟩
    let init := mem.insert m.fresh (fun _ => .nil)
    let code := familyCode (familyArity cs)
    let ops := Op.allocate 0 :: code.map Op.put
    ∃ done_, runOps m ops = some ⟨familyRegs m.fresh cs,done_⟩ ∧
      ∀ u f, read done_ u f = observed (familyRegs m.fresh cs) code u f (read init u f) := by
  let m : Memory := ⟨childrenRegs cs,mem⟩
  let init := mem.insert m.fresh (fun _ => .nil)
  let code := familyCode (familyArity cs)
  let ops := Op.allocate 0 :: code.map Op.put
  have ready' : ready (familyRegs m.fresh cs) init code := by
    apply family_ready
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · simp [init]
    · obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (live x hx)
      have hn : x ≠ m.fresh := fun eq => m.fresh_absent (eq ▸ Finmap.mem_of_lookup_eq_some hv)
      simp [init,Finmap.lookup_insert_of_ne,hn,hv]
  obtain ⟨done_,hc,hr⟩ := fields_final code _ init ready'
  have alloc : (Op.allocate 0).apply m = some ⟨familyRegs m.fresh cs,init⟩ := by
    change some (Memory.mk (Function.update (childrenRegs cs) 0 (.ptr m.fresh)) init) = _
    rw [set_parent]
  have completed : runOps m ops = some ⟨familyRegs m.fresh cs,done_⟩ := by
    simp [ops,runOps,alloc,runPuts,hc]
  exact ⟨done_,completed,hr⟩

/-- Build a new parent directly from live child pointers. Its address is
returned in register zero. The instruction count includes allocation and the
peak bound includes every state between allocation and the last backlink. -/
theorem allocateFamily (cs : Children ℕ) (mem : Storage) (live : ∀ x ∈ cs.list, (mem.lookup x).isSome) :
    let m : Memory := ⟨childrenRegs cs,mem⟩
    let ops := Op.allocate 0 :: (familyCode (familyArity cs)).map Op.put
    ∃ done_, ∃ run : (program ops).Call (m.atPC ops 0)
      ((Memory.mk (familyRegs m.fresh cs) done_).atPC ops ⟨ops.length,by omega⟩),
      run.time = cs.list.length+5 ∧ run.space ≤ mem.keys.card+1 ∧ m.fresh ∉ mem.keys ∧
      (∀ x ∈ cs.list, read done_ x 2 = some (.ptr m.fresh)) ∧
      ∀ j : Fin 4, read done_ m.fresh ⟨3+j.val,by omega⟩ =
        some (((cs.list[j.val]?).map Word.ptr).getD .nil) := by
  let m : Memory := ⟨childrenRegs cs,mem⟩
  let init := mem.insert m.fresh (fun _ => .nil)
  let code := familyCode (familyArity cs)
  let ops := Op.allocate 0 :: code.map Op.put
  obtain ⟨done_,completed,hr⟩ := buildFamily cs mem live
  obtain ⟨r,ht,hs⟩ := run_program ops m _ completed
  refine ⟨done_,r,ht.trans ?_,hs.trans ?_,m.fresh_absent,family_readback _ cs init _ hr⟩
  · cases cs <;> rfl
  · cases cs <;> simp [ops,code,familyCode,familyArity,Op.allocations,m]

/-- Splice out the middle node of an interior triple and reclaim its record.
The two survivors become neighbors. No extra records are needed. -/
theorem releaseInterior (l x r : ℕ) (mem : Storage) (hx : x ∈ mem)
    (distinct : [l,x,r].Nodup) (hl : (mem.lookup l).isSome) (hr : (mem.lookup r).isSome) :
    let reg := reg4 l x r 0
    let ops := [Op.put ⟨0,1,2⟩,.put ⟨2,0,0⟩,.release 1]
    ∃ done_, ∃ call : (program ops).Call ((Memory.mk reg mem).atPC ops 0)
      ((Memory.mk reg done_).atPC ops ⟨ops.length,by omega⟩),
      call.time = 3 ∧ call.space ≤ mem.keys.card ∧ done_.lookup x = none ∧
        read done_ l 1 = some (.ptr r) ∧ read done_ r 0 = some (.ptr l) := by
  let reg := reg4 l x r 0
  let p : Put := ⟨0,1,2⟩
  let q : Put := ⟨2,0,0⟩
  let ops := [Op.put p,.put q,.release 1]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at distinct
  obtain ⟨⟨lx,lr⟩,xr,_⟩ := distinct
  obtain ⟨vl,hvl⟩ := Option.isSome_iff_exists.mp hl
  obtain ⟨vr,hvr⟩ := Option.isSome_iff_exists.mp hr
  let afterLeft := mem.insert l (Function.update vl 1 (.ptr r))
  let afterRight := afterLeft.insert r (Function.update vr 0 (.ptr l))
  let done_ := afterRight.erase x
  have finish : runOps ⟨reg,mem⟩ ops = some ⟨reg,done_⟩ := by
    simp [ops,runOps,Op.apply,p,q,reg,change,reg4,hvl,hvr,Finmap.lookup_insert_of_ne,
      Ne.symm lr,done_,afterRight,afterLeft,Finmap.mem_insert,hx]
  obtain ⟨call,ht,hs⟩ := run_program ops _ _ finish
  refine ⟨done_,call,ht,by simpa [ops,Op.allocations] using hs,by simp [done_],?_,?_⟩
  · simp [done_,read,afterRight,afterLeft,Finmap.lookup_erase_ne,Finmap.lookup_insert_of_ne,lx,lr]
  · simp [done_,read,afterRight,Finmap.lookup_erase_ne,Ne.symm xr]

end DCH.FingerTree.Code
