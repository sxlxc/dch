module

public import DCH.Opaque.DSL
public import DCH.Opaque.Model
public import Mathlib.Data.Fintype.EquivFin

/-! Compilation of finite families of blocks. Each label denotes a subtree
of a block with its continuation attached. Identical subtrees may share a
label. The cost of a block bounds its primitive time and additional space,
uniformly over all physical allocation choices. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine
open scoped Classical

inductive Finish (R L : Type) where
  | halt
  | jump (next : L)
  | eq (x y : R) (yes no : L)
  | lt (x y : R) (yes no : L)

structure Program (R F L : Type) where
  body : L → Block R F
  exit : L → Finish R L

variable {R F L : Type}

def Finish.WP (e : Finish R L) (stop : Prop) (next : L → Prop) (s : Mem R F) : Prop :=
  match e with
  | .halt => stop
  | .jump i => next i
  | .eq x y i j => if s.reg x = s.reg y then next i else next j
  | .lt x y i j => ∃ a b, s.reg x = .scalar a ∧ s.reg y = .scalar b ∧
      (if a < b then next i else next j)

def Block.cost : Block R F → ℕ
  | .skip => 0
  | .seq b c => b.cost + c.cost
  | .eq _ _ b c | .lt _ _ b c => max b.cost c.cost + 1
  | _ => 1

namespace Program

inductive Tree (R F L : Type) where
  | last (e : Finish R L)
  | node (inst : Instruction R F Unit) (k : Tree R F L)
  | fork (less : Bool) (x y : R) (yes no : Tree R F L)

def emit : Block R F → Tree R F L → Tree R F L
  | .skip, k => k
  | .seq b c, k => emit b (emit c k)
  | .clear d, k => .node (.clear d ()) k
  | .const v d, k => .node (.constant v d ()) k
  | .copy x d, k => .node (.copy x d ()) k
  | .arith op x y d, k => .node (.arithmetic op x y d ()) k
  | .alloc d, k => .node (.alloc d ()) k
  | .release p, k => .node (.release p ()) k
  | .read p f d, k => .node (.read p f d ()) k
  | .write p f x, k => .node (.write p f x ()) k
  | .eq x y b c, k => .fork false x y (emit b k) (emit c k)
  | .lt x y b c, k => .fork true x y (emit b k) (emit c k)

def Tree.nodes : Tree R F L → Finset (Tree R F L)
  | .last e => {.last e}
  | .node i k => insert (.node i k) k.nodes
  | .fork t x y b c => insert (.fork t x y b c) (b.nodes ∪ c.nodes)

theorem Tree.self_mem (t : Tree R F L) : t ∈ t.nodes := by cases t <;> simp [Tree.nodes]

theorem nodes_emit (b : Block R F) (k : Tree R F L) : k.nodes ⊆ (emit b k).nodes := by
  induction b generalizing k with
  | skip => exact Finset.Subset.refl _
  | seq b c ib ic => exact (ic k).trans (ib _)
  | eq _ _ _ _ ib _ | lt _ _ _ _ ib _ =>
    exact (ib k).trans ((Finset.subset_union_left).trans (Finset.subset_insert ..))
  | _ => exact Finset.subset_insert ..

abbrev Index (X : Type) [Fintype X] := Fin (Fintype.card X)

def row {X : Type} [Fintype X] (r : X → Word) : Index X → Word :=
  fun j => r ((Fintype.equivFin X).symm j)

@[simp] theorem row_at {X : Type} [Fintype X] (r : X → Word) (i : X) :
    row r (Fintype.equivFin X i) = r i := by simp [row]

theorem row_put {X : Type} [Fintype X] [DecidableEq X] (r : X → Word) (i : X) (w : Word) :
    row (Function.update r i w) = Function.update (row r) (Fintype.equivFin X i) w := by
  funext j
  obtain ⟨x, rfl⟩ := (Fintype.equivFin X).surjective j
  by_cases h : x = i
  · subst x; simp
  · simp [Function.update_of_ne h, Function.update_of_ne ((Fintype.equivFin X).injective.ne h)]

abbrev Heap (F : Type) := Finmap (fun _ : ℕ => F → Word)

section
variable [Fintype F]

def heap (h : Heap F) : Heap (Index F) :=
  Finmap.keysLookupEquiv.symm
    ⟨⟨h.keys, fun i => (h.lookup i).map row⟩, fun i => by simp [Finmap.lookup_isSome, Finmap.mem_keys]⟩

@[simp] theorem keys (h : Heap F) : (heap h).keys = h.keys := by simp [heap]
@[simp] theorem lookup (h : Heap F) (i : ℕ) : (heap h).lookup i = (h.lookup i).map row := by
  simp [heap]

theorem insert_heap (h : Heap F) (i : ℕ) (r : F → Word) :
    heap (h.insert i r) = (heap h).insert i (row r) := by
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j = i
  · subst j; simp
  · simp [Finmap.lookup_insert_of_ne _ eq]

theorem erase_heap (h : Heap F) (i : ℕ) : heap (h.erase i) = (heap h).erase i := by
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j = i
  · subst j; simp
  · simp [Finmap.lookup_erase_ne eq]

end

variable (P : Program R F L) [Fintype L]

def tree (i : L) := emit (P.body i) (.last (P.exit i))

def nodes := insert (.last .halt) (Finset.univ.biUnion fun i => (P.tree i).nodes)

theorem subset_nodes (i : L) : (P.tree i).nodes ⊆ P.nodes := by
  intro t ht
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩)

abbrev Label := Index ↥P.nodes

def addr (t : Tree R F L) : P.Label :=
  Fintype.equivFin ↥P.nodes (if h : t ∈ P.nodes then ⟨t, h⟩ else ⟨.last .halt, Finset.mem_insert_self ..⟩)

def entry (i : L) : P.Label := P.addr (P.tree i)

def cost : ℕ := Finset.univ.sup (fun i => (P.body i).cost) + 1

theorem cost_pos : 0 < P.cost := Nat.succ_pos _

variable [Fintype R] [Fintype F] [Nonempty R]

def code : Tree R F L → Instruction (Index R) (Index F) P.Label
  | .last .halt => .halt
  | .last (.jump i) =>
    let r := Fintype.equivFin R (Classical.arbitrary R)
    .equal r r (P.entry i) (P.entry i)
  | .last (.eq x y i j) => .equal (Fintype.equivFin R x) (Fintype.equivFin R y) (P.entry i) (P.entry j)
  | .last (.lt x y i j) => .less (Fintype.equivFin R x) (Fintype.equivFin R y) (P.entry i) (P.entry j)
  | .fork true x y i j => .less (Fintype.equivFin R x) (Fintype.equivFin R y) (P.addr i) (P.addr j)
  | .fork false x y i j => .equal (Fintype.equivFin R x) (Fintype.equivFin R y) (P.addr i) (P.addr j)
  | .node inst k =>
    let r := Fintype.equivFin R
    let f := Fintype.equivFin F
    let l := P.addr k
    match inst with
    | .halt => .halt
    | .clear d _ => .clear (r d) l
    | .constant v d _ => .constant v (r d) l
    | .copy x d _ => .copy (r x) (r d) l
    | .arithmetic op x y d _ => .arithmetic op (r x) (r y) (r d) l
    | .alloc d _ => .alloc (r d) l
    | .release p _ => .release (r p) l
    | .read p j d _ => .read (r p) (f j) (r d) l
    | .write p j x _ => .write (r p) (f j) (r x) l
    | .equal x y _ _ => .equal (r x) (r y) l l
    | .less x y _ _ => .less (r x) (r y) l l

def machine : PointerMachine :=
  ⟨Fintype.card R, Fintype.card F, Fintype.card ↥P.nodes,
    fun i => P.code ((Fintype.equivFin ↥P.nodes).symm i).val⟩

theorem instr {t : Tree R F L} (live : t ∈ P.nodes) : P.machine.code (P.addr t) = P.code t := by
  simp [machine, addr, live]

def port : R ↪ Fin P.machine.registers := (Fintype.equivFin R).toEmbedding

def atTree (t : Tree R F L) (s : Mem R F) : P.machine.State := ⟨P.addr t, row s.reg, heap s.heap⟩

def state (i : L) (s : Mem R F) : P.machine.State := P.atTree (P.tree i) s

def final (i : L) (s : Mem R F) : P.machine.State := P.atTree (.last (P.exit i)) s

@[simp] theorem state_keys (i : L) (s : Mem R F) : (P.state i s).heap.keys = s.heap.keys :=
  keys _

@[simp] theorem state_reg (i : L) (s : Mem R F) (r : R) : (P.state i s).reg (P.port r) = s.reg r :=
  row_at _ _

@[simp] theorem final_reg (i : L) (s : Mem R F) (r : R) : (P.final i s).reg (P.port r) = s.reg r :=
  row_at _ _

theorem state_pc (i : L) (s : Mem R F) : P.state i s = {P.final i s with pc := P.entry i} := rfl

theorem state_empty (i : L) :
    P.state i ⟨fun _ => .nil, ∅⟩ = ⟨P.entry i, fun _ => .nil, ∅⟩ := by
  have empty : heap (∅ : Heap F) = ∅ := by apply Finmap.ext_lookup; simp
  simp only [state, atTree, empty]; rfl

theorem state_put [DecidableEq R] (i : L) (s : Mem R F) (d : R) (w : Word) :
    P.state i (s.put d w) = {P.state i s with reg := Function.update (P.state i s).reg (P.port d) w} := by
  simp only [state, atTree, Mem.put, row_put]; rfl

omit [Fintype F] in
private theorem insert_bound (h : Heap F) (a : ℕ) (v : F → Word) :
    (h.insert a v).keys.card ≤ h.keys.card + 1 := by
  have he : (h.insert a v).keys = insert a h.keys := by ext; simp [Finmap.mem_keys]
  rw [he]
  exact Finset.card_insert_le ..

theorem tree_keys (t : Tree R F L) (s : Mem R F) : (P.atTree t s).heap.keys = s.heap.keys := keys _

variable [DecidableEq R] [DecidableEq F]

private theorem emit_sound (b : Block R F) {k : Tree R F L}
    {s : Mem R F} {q : Mem R F → Prop} {post : P.machine.State → Prop} {peak n : ℕ}
    (sub : (emit b k).nodes ⊆ P.nodes)
    (bound : s.heap.keys.card + b.cost ≤ peak) (wp : b.WP s q)
    (cont : ∀ t, q t → t.heap.keys.card ≤ s.heap.keys.card + b.cost →
      P.machine.Must post peak n (P.atTree k t)) :
    P.machine.Must post peak (n + b.cost) (P.atTree (emit b k) s) := by
  induction b generalizing k s q n with
  | skip => exact cont _ wp le_rfl
  | seq b c ib ic =>
    rw [Block.cost, Nat.add_comm b.cost, ← Nat.add_assoc] at ⊢
    rw [Block.cost] at bound cont
    refine ib sub (by omega) wp ?_
    intro t ht size
    refine ic ((nodes_emit b _).trans sub) (by omega) ht ?_
    exact fun u hu size' => cont u hu (by omega)
  | clear d | const _ d | copy _ d =>
    have inst := P.instr (sub (Tree.self_mem _))
    simp only [emit, code] at inst
    rw [Block.WP] at wp
    refine Must.step ?_ ?_
    · rw [tree_keys]; exact (Nat.le_add_right ..).trans bound
    intro a _
    refine ⟨_, ?_, cont _ wp (Nat.le_add_right ..)⟩
    simp [PointerMachine.stepAt, atTree, emit, inst, Mem.put, row_put]
    rfl
  | arith op x y d =>
    have inst := P.instr (sub (Tree.self_mem _))
    simp only [emit, code] at inst
    obtain ⟨u, v, hx, hy, hp⟩ := wp
    refine Must.step ?_ ?_
    · rw [tree_keys]; exact (Nat.le_add_right ..).trans bound
    intro a _
    refine ⟨_, ?_, cont _ hp (Nat.le_add_right ..)⟩
    simp [PointerMachine.stepAt, atTree, emit, inst, Mem.put, row_put, hx, hy]
    rfl
  | alloc d =>
    have inst := P.instr (sub (Tree.self_mem _))
    simp only [emit, code] at inst
    refine Must.step ?_ ?_
    · rw [tree_keys]; exact (Nat.le_add_right ..).trans bound
    intro a fresh
    rw [tree_keys] at fresh
    refine ⟨_, ?_, cont _ (wp a fresh) (insert_bound ..)⟩
    simp [PointerMachine.stepAt, atTree, emit, inst, Mem.put, row_put, insert_heap]
    rfl
  | release p =>
    have inst := P.instr (sub (Tree.self_mem _))
    simp only [emit, code] at inst
    obtain ⟨i, ptr, live, hp⟩ := wp
    refine Must.step ?_ ?_
    · rw [tree_keys]; exact (Nat.le_add_right ..).trans bound
    intro a _
    refine ⟨_, ?_, cont _ hp ?_⟩
    · have mem : i ∈ heap s.heap := by
        rw [← Finmap.mem_keys, keys]; exact Finmap.mem_keys.mpr live
      simp [PointerMachine.stepAt, atTree, emit, inst, ptr, erase_heap, guard]
      erw [ite_eq_left mem]; rfl
    · simp only [Finmap.keys_erase]
      exact Finset.card_erase_le.trans (Nat.le_add_right ..)
  | read p f d =>
    have inst := P.instr (sub (Tree.self_mem _))
    simp only [emit, code] at inst
    obtain ⟨i, r, ptr, rd, hp⟩ := wp
    refine Must.step ?_ ?_
    · rw [tree_keys]; exact (Nat.le_add_right ..).trans bound
    intro a _
    refine ⟨_, ?_, cont _ hp (Nat.le_add_right ..)⟩
    simp [PointerMachine.stepAt, atTree, emit, inst, Mem.put, row_put, ptr]
    erw [lookup s.heap i, rd]
    simp
    erw [Option.bind_some, row_at r f]
    rfl
  | write p f x =>
    have inst := P.instr (sub (Tree.self_mem _))
    simp only [emit, code] at inst
    obtain ⟨i, r, ptr, rd, hp⟩ := wp
    refine Must.step ?_ ?_
    · rw [tree_keys]; exact (Nat.le_add_right ..).trans bound
    intro a _
    refine ⟨_, ?_, cont _ hp (insert_bound ..)⟩
    simp [PointerMachine.stepAt, atTree, emit, inst, row_put, ptr, insert_heap]
    erw [lookup s.heap i, rd]
    rfl
  | eq x y b c ib ic | lt x y b c ib ic =>
    have inst := P.instr (sub (Tree.self_mem _))
    simp only [emit, code] at inst
    simp only [emit, Tree.nodes, Finset.insert_subset_iff, Finset.union_subset_iff] at sub
    rw [Block.cost] at bound cont ⊢
    refine Must.step ?_ ?_
    · rw [tree_keys]; omega
    intro a _
    have yes (h : b.WP s q) :=
      (ib sub.2.1 (by omega) h (fun t ht hs => cont t ht (by omega))).mono
        (show n + b.cost ≤ n + max b.cost c.cost from by omega)
    have no (h : c.WP s q) :=
      (ic sub.2.2 (by omega) h (fun t ht hs => cont t ht (by omega))).mono
        (show n + c.cost ≤ n + max b.cost c.cost from by omega)
    rw [Block.WP] at wp
    first
    | (by_cases eq : s.reg x = s.reg y
       · rw [ite_eq_left eq] at wp
         refine ⟨_, ?_, yes wp⟩
         simp [PointerMachine.stepAt, atTree, emit, inst, eq]
       · rw [ite_eq_right eq] at wp
         refine ⟨_, ?_, no wp⟩
         simp [PointerMachine.stepAt, atTree, emit, inst, eq])
    | (obtain ⟨u, v, hx, hy, hp⟩ := wp
       by_cases lt : u < v
       · rw [ite_eq_left lt] at hp
         refine ⟨_, ?_, yes hp⟩
         simp [PointerMachine.stepAt, atTree, emit, inst, hx, hy, lt]
       · rw [ite_eq_right lt] at hp
         refine ⟨_, ?_, no hp⟩
         simp [PointerMachine.stepAt, atTree, emit, inst, hx, hy, lt])

omit [DecidableEq R] [DecidableEq F] in
private theorem last_sound (e : Finish R L) {s : Mem R F} {post : P.machine.State → Prop} {peak n : ℕ}
    (live : .last e ∈ P.nodes) (bound : s.heap.keys.card ≤ peak)
    (wp : e.WP (post (P.atTree (.last e) s))
      (fun j => P.machine.Must post peak n (P.state j s)) s) :
    P.machine.Must post peak (n + 1) (P.atTree (.last e) s) := by
  have inst := P.instr live
  have space : (P.atTree (.last e) s).heap.keys.card ≤ peak := by rw [tree_keys]; exact bound
  cases e with
  | halt => exact Must.halt inst wp space
  | jump i =>
    refine Must.step space fun a _ => ⟨P.state i s, ?_, wp⟩
    simp [PointerMachine.stepAt, state, atTree, inst, code, entry]
  | eq x y i j =>
    refine Must.step space ?_
    intro a _
    rw [Finish.WP] at wp
    by_cases eq : s.reg x = s.reg y
    · rw [ite_eq_left eq] at wp
      refine ⟨_, ?_, wp⟩
      simp [PointerMachine.stepAt, state, atTree, inst, code, entry, eq]
    · rw [ite_eq_right eq] at wp
      refine ⟨_, ?_, wp⟩
      simp [PointerMachine.stepAt, state, atTree, inst, code, entry, eq]
  | lt x y i j =>
    refine Must.step space ?_
    intro a _
    obtain ⟨u, v, hx, hy, hp⟩ := wp
    by_cases lt : u < v
    · rw [ite_eq_left lt] at hp
      refine ⟨_, ?_, hp⟩
      simp [PointerMachine.stepAt, state, atTree, inst, code, entry, hx, hy, lt]
    · rw [ite_eq_right lt] at hp
      refine ⟨_, ?_, hp⟩
      simp [PointerMachine.stepAt, state, atTree, inst, code, entry, hx, hy, lt]

/-- One block and its exit take at most the uniform cost, with room for
at most that many new records, for every physical allocator. -/
theorem sound {i : L} {s : Mem R F} {post : P.machine.State → Prop} {peak n : ℕ}
    (bound : s.heap.keys.card + P.cost ≤ peak)
    (wp : (P.body i).WP s (fun t => (P.exit i).WP (post (P.final i t))
      (fun j => P.machine.Must post peak n (P.state j t)) t)) :
    P.machine.Must post peak (n + P.cost) (P.state i s) := by
  have le : (P.body i).cost + 1 ≤ P.cost :=
    Nat.succ_le_succ (Finset.le_sup (f := fun j => (P.body j).cost) (Finset.mem_univ i))
  have inc := P.subset_nodes i
  refine Must.mono (P.emit_sound (P.body i) (n := n + 1) (k := .last (P.exit i))
    inc (by omega) wp ?_) (by omega)
  intro t ht size
  have live := inc (nodes_emit (P.body i) (.last (P.exit i)) (Tree.self_mem _))
  exact P.last_sound (P.exit i) live (by omega) ht

end Program
end DCH.Opaque
