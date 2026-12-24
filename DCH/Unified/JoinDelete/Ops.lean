module

public import DCH.Unified.PhysJoinDelete
import Mathlib.Tactic

/-! Primitive 10-field `PointerMachine` combinators, disjoint-heap framing lemmas,
and linear-time zero-overhead linked-list / doubly-linked-list routines used by
`DCH.Unified.JoinDelete`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

/-! ### Disjoint-heap framing helpers -/

theorem rows_disjoint_comm {F : ℕ} {h1 h2 : Rows F} (h : h1.Disjoint h2) : h2.Disjoint h1 :=
  fun i hi2 hi1 => h i hi1 hi2

theorem rows_disjoint_iff_keys {F : ℕ} {h1 h2 : Rows F} :
    h1.Disjoint h2 ↔ Disjoint h1.keys h2.keys := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hi1 hi2
    exact h i (Finmap.mem_keys.mp hi1) (Finmap.mem_keys.mp hi2)
  · intro h i hi1 hi2
    exact h (Finmap.mem_keys.mpr hi1) (Finmap.mem_keys.mpr hi2)

theorem rows_union_card {F : ℕ} {h1 h2 : Rows F} (h : h1.Disjoint h2) :
    (h1 ∪ h2).keys.card = h1.keys.card + h2.keys.card := by
  rw [Finmap.keys_union, Finset.card_union_of_disjoint (rows_disjoint_iff_keys.mp h)]

theorem rows_union_comm {F : ℕ} {h1 h2 : Rows F} (h : h1.Disjoint h2) :
    h1 ∪ h2 = h2 ∪ h1 := by
  apply Finmap.ext_lookup
  intro i
  by_cases hi1 : i ∈ h1
  · have hi2 : i ∉ h2 := fun m => h i hi1 m
    rw [Finmap.lookup_union_left hi1, Finmap.lookup_union_right hi2]
  · by_cases hi2 : i ∈ h2
    · rw [Finmap.lookup_union_right hi1, Finmap.lookup_union_left hi2]
    · rw [Finmap.lookup_union_right hi1, Finmap.lookup_union_right hi2,
        Finmap.lookup_eq_none.mpr hi1, Finmap.lookup_eq_none.mpr hi2]

theorem rows_union_assoc {F : ℕ} (h1 h2 h3 : Rows F) :
    (h1 ∪ h2) ∪ h3 = h1 ∪ (h2 ∪ h3) := by
  apply Finmap.ext_lookup
  intro i
  by_cases hi1 : i ∈ h1
  · have hi12 : i ∈ h1 ∪ h2 := Finmap.mem_union.mpr (.inl hi1)
    rw [Finmap.lookup_union_left hi12, Finmap.lookup_union_left hi1, Finmap.lookup_union_left hi1]
  · by_cases hi2 : i ∈ h2
    · have hi12 : i ∈ h1 ∪ h2 := Finmap.mem_union.mpr (.inr hi2)
      rw [Finmap.lookup_union_left hi12, Finmap.lookup_union_right hi1,
        Finmap.lookup_union_right hi1, Finmap.lookup_union_left hi2]
    · have hi12 : i ∉ h1 ∪ h2 := fun m => (Finmap.mem_union.mp m).elim hi1 hi2
      rw [Finmap.lookup_union_right hi12, Finmap.lookup_union_right hi1,
        Finmap.lookup_union_right hi2]

theorem rows_disjoint_union_left {F : ℕ} {h1 h2 h3 : Rows F} :
    (h1 ∪ h2).Disjoint h3 ↔ h1.Disjoint h3 ∧ h2.Disjoint h3 := by
  simp only [rows_disjoint_iff_keys, Finmap.keys_union, Finset.disjoint_union_left]

theorem rows_disjoint_union_right {F : ℕ} {h1 h2 h3 : Rows F} :
    h1.Disjoint (h2 ∪ h3) ↔ h1.Disjoint h2 ∧ h1.Disjoint h3 := by
  simp only [rows_disjoint_iff_keys, Finmap.keys_union, Finset.disjoint_union_right]

theorem rows_insert_union {F : ℕ} {h1 h2 : Rows F} {a : ℕ} {row : Fin F → Word}
    (ha : a ∉ h2) : (h1 ∪ h2).insert a row = h1.insert a row ∪ h2 := by
  apply Finmap.ext_lookup
  intro i
  by_cases eq : i = a
  · subst eq
    rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)),
      Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ eq]
    by_cases hi1 : i ∈ h1
    · rw [Finmap.lookup_union_left hi1,
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hi1)),
        Finmap.lookup_insert_of_ne _ eq]
    · have hn : i ∉ h1.insert a row := fun m => (Finmap.mem_insert.mp m).elim eq hi1
      rw [Finmap.lookup_union_right hi1, Finmap.lookup_union_right hn]

theorem rows_erase_union {F : ℕ} {h1 h2 : Rows F} {a : ℕ} (ha : a ∉ h2) :
    (h1 ∪ h2).erase a = h1.erase a ∪ h2 := by
  apply Finmap.ext_lookup
  intro i
  by_cases eq : i = a
  · subst eq
    have hn : i ∉ h1.erase i := Finmap.notMem_erase_self
    rw [Finmap.lookup_erase, Finmap.lookup_union_right hn, Finmap.lookup_eq_none.mpr ha]
  · rw [Finmap.lookup_erase_ne eq]
    by_cases hi1 : i ∈ h1
    · have hm : i ∈ h1.erase a := (Finmap.mem_erase).mpr ⟨eq, hi1⟩
      rw [Finmap.lookup_union_left hi1, Finmap.lookup_union_left hm, Finmap.lookup_erase_ne eq]
    · have hn : i ∉ h1.erase a := fun m => hi1 (Finmap.mem_erase.mp m).2
      rw [Finmap.lookup_union_right hi1, Finmap.lookup_union_right hn]

theorem rows_disjoint_insert_left {F : ℕ} {h1 h2 : Rows F} {a : ℕ} {row : Fin F → Word}
    (hd : h1.Disjoint h2) (ha : a ∉ h2) : (h1.insert a row).Disjoint h2 := by
  intro i hi1 hi2
  rcases Finmap.mem_insert.mp hi1 with rfl | hmem
  · exact ha hi2
  · exact hd i hmem hi2

theorem rows_disjoint_erase_left {F : ℕ} {h1 h2 : Rows F} {a : ℕ}
    (hd : h1.Disjoint h2) : (h1.erase a).Disjoint h2 := by
  intro i hi1 hi2
  exact hd i (Finmap.mem_erase.mp hi1).2 hi2

theorem fresh_notMem {F : ℕ} (h : Rows F) : h.keys.sup Nat.succ ∉ h.keys :=
  fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)

theorem fresh_notMem_heap {F : ℕ} (h : Rows F) : h.keys.sup Nat.succ ∉ h :=
  fun hi => fresh_notMem h (Finmap.mem_keys.mpr hi)

theorem keys_insert_eq {F : ℕ} (h : Rows F) (a : ℕ) (row : Fin F → Word) :
    (h.insert a row).keys = insert a h.keys := by
  ext i; simp [Finmap.mem_keys]

theorem keys_insert_card_of_mem {F : ℕ} {h : Rows F} {a : ℕ} (row : Fin F → Word)
    (ha : a ∈ h.keys) : (h.insert a row).keys.card = h.keys.card := by
  rw [keys_insert_eq, Finset.insert_eq_of_mem ha]

theorem keys_insert_card_of_notMem {F : ℕ} {h : Rows F} {a : ℕ} (row : Fin F → Word)
    (ha : a ∉ h.keys) : (h.insert a row).keys.card = h.keys.card + 1 := by
  rw [keys_insert_eq, Finset.card_insert_of_notMem ha]

theorem keys_erase_card_of_mem {F : ℕ} {h : Rows F} {a : ℕ} (ha : a ∈ h.keys) :
    (h.erase a).keys.card + 1 = h.keys.card := by
  rw [Finmap.keys_erase, Finset.card_erase_of_mem ha]
  exact Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨a, ha⟩)

theorem keys_erase_card_le {F : ℕ} (h : Rows F) (a : ℕ) :
    (h.erase a).keys.card ≤ h.keys.card := by
  rw [Finmap.keys_erase]; exact Finset.card_erase_le

/-! ### Primitive 10-field instructions & control combinators -/

section Combinators
variable {R F : ℕ}

/-- Execute a single non-branching `Instruction` and halt. -/
def instr1 (op : Fin 2 → Instruction (Fin R) (Fin F) (Fin 2)) : Routine R F := ⟨2, 0, op⟩

def rClear (d : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .clear d 1 else .halt⟩

def rConst (v : ℝ) (d : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .constant v d 1 else .halt⟩

def rCopy (src dst : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .copy src dst 1 else .halt⟩

def rArith (ar : Arithmetic) (x y dst : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .arithmetic ar x y dst 1 else .halt⟩

def rRead (base : Fin R) (f : Fin F) (dst : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .read base f dst 1 else .halt⟩

def rWrite (base : Fin R) (f : Fin F) (src : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .write base f src 1 else .halt⟩

def rAlloc (dst : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .alloc dst 1 else .halt⟩

def rFree (p : Fin R) : Routine R F :=
  ⟨2, 0, fun i => if i = 0 then .release p 1 else .halt⟩

/-- While-not-equal loop: executes `body` while `s.reg x ≠ s.reg y`. -/
def repeatWhileNeq (x y guardReg : Fin R) (body : Routine R F) : Routine R F where
  labels := body.labels + 2
  first := 0
  code := Fin.cases (.equal x y 1 body.first.succ.succ) (Fin.cases .halt (fun i =>
    match body.code i with
    | .halt => .equal guardReg guardReg 0 0
    | op => FingerTree.Code.Link.rename (fun z => z.succ.succ) op))

/-- Partial trace of a routine from its entry PC back to its entry PC. -/
def LoopRunsTo (W : Routine R F) (s t : Store R F) (k p : ℕ) : Prop :=
  Trace W.machine (W.state W.first s) (W.state W.first t) k p

theorem LoopRunsTo.refl (W : Routine R F) (s : Store R F) : LoopRunsTo W s s 0 s.size :=
  Trace.refl _

theorem LoopRunsTo.trans {W : Routine R F} {a b c : Store R F} {k1 p1 k2 p2 : ℕ}
    (h1 : LoopRunsTo W a b k1 p1) (h2 : LoopRunsTo W b c k2 p2) :
    LoopRunsTo W a c (k1 + k2) (max p1 p2) :=
  h1.then_ h2

theorem LoopRunsTo.mono {W : Routine R F} {a b : Store R F} {k p k' p' : ℕ}
    (h : LoopRunsTo W a b k p) (hk : k ≤ k') (hp : p ≤ p') : LoopRunsTo W a b k' p' :=
  h.weaken hk hp

theorem whileNeq_done {x y g : Fin R} {body : Routine R F} {s : Store R F}
    (heq : s.reg x = s.reg y) :
    (repeatWhileNeq x y g body).Runs s s 1 s.size := by
  let W := repeatWhileNeq x y g body
  have st : W.machine.step (W.state W.first s) = some (W.state (1 : Fin (body.labels + 2)) s) := by
    simp [W, repeatWhileNeq, Routine.machine, Routine.state, PointerMachine.step, heq]
  exact ⟨(1 : Fin (body.labels + 2)), rfl, (Trace.step st (Trace.refl _)).weaken le_rfl (by simp [Routine.state, Store.size])⟩

theorem whileNeq_step_to {x y g : Fin R} {body : Routine R F} {s t : Store R F} {kt pt : ℕ}
    (hne : s.reg x ≠ s.reg y) (first : body.Runs s t kt pt) :
    LoopRunsTo (repeatWhileNeq x y g body) s t (kt + 2) (max (max s.size pt) t.size) := by
  let W := repeatWhileNeq x y g body
  obtain ⟨last, halt, walk⟩ := first
  let embed : Fin body.labels → Fin (body.labels + 2) := fun i => i.succ.succ
  have enter : W.machine.step (W.state W.first s) = some (W.state (embed body.first) s) := by
    simp [W, repeatWhileNeq, Routine.machine, Routine.state, PointerMachine.step, hne, embed]
  have mid := Routine.lift_trace body W embed
    (fun i h => by cases e : body.code i <;> simp_all [W, repeatWhileNeq, embed]) walk
  have back : W.machine.step (W.state (embed last) t) = some (W.state W.first t) := by
    simp [W, repeatWhileNeq, Routine.machine, Routine.state, embed, halt, PointerMachine.step]
  have out := (Trace.step enter mid).then_ (Trace.step back (Trace.refl _))
  exact out.weaken (by omega) (by
    change max (max s.size pt) (max t.size t.size) ≤ max (max s.size pt) t.size
    rw [max_self])

theorem whileNeq_finish {x y g : Fin R} {body : Routine R F} {s t : Store R F} {k p : ℕ}
    (tr : LoopRunsTo (repeatWhileNeq x y g body) s t k p) (heq : t.reg x = t.reg y) :
    (repeatWhileNeq x y g body).Runs s t (k + 1) (max p t.size) := by
  obtain ⟨last, halt, done⟩ := whileNeq_done (x := x) (y := y) (g := g) (body := body) heq
  exact ⟨last, halt, tr.then_ done⟩

theorem whileNeq_step {x y g : Fin R} {body : Routine R F} {s t u : Store R F} {kt pt ku pu : ℕ}
    (hne : s.reg x ≠ s.reg y) (first : body.Runs s t kt pt)
    (rest : (repeatWhileNeq x y g body).Runs t u ku pu) :
    (repeatWhileNeq x y g body).Runs s u (kt + 2 + ku) (max (max s.size pt) (max t.size pu)) := by
  obtain ⟨last, halt, suf⟩ := rest
  have pre := whileNeq_step_to (g := g) hne first
  exact ⟨last, halt, (pre.then_ suf).weaken (by omega) (by simp [max_assoc])⟩

/-! ### Execution lemmas for single instructions -/

theorem rClear_runs (s : Store R F) (d : Fin R) :
    (rClear (F := F) d).Runs s (s.put d .nil) 1 s.size := by
  have st : (rClear (F := F) d).machine.step ((rClear d).state (rClear d).first s) =
      some ((rClear d).state (1 : Fin 2) (s.put d .nil)) := rfl
  exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl (by simp [Routine.state, Store.size, Store.put])⟩

theorem rConst_runs (s : Store R F) (v : ℝ) (d : Fin R) :
    (rConst (F := F) v d).Runs s (s.put d (.scalar v)) 1 s.size := by
  have st : (rConst (F := F) v d).machine.step ((rConst v d).state (rConst v d).first s) =
      some ((rConst v d).state (1 : Fin 2) (s.put d (.scalar v))) := rfl
  exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl (by simp [Routine.state, Store.size, Store.put])⟩

theorem rCopy_runs (s : Store R F) (src dst : Fin R) :
    (rCopy (F := F) src dst).Runs s (s.put dst (s.reg src)) 1 s.size := by
  have st : (rCopy (F := F) src dst).machine.step ((rCopy src dst).state (rCopy src dst).first s) =
      some ((rCopy src dst).state (1 : Fin 2) (s.put dst (s.reg src))) := rfl
  exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl (by simp [Routine.state, Store.size, Store.put])⟩

theorem rArith_runs (s : Store R F) (ar : Arithmetic) (x y dst : Fin R) {vx vy : ℝ}
    (hx : s.reg x = .scalar vx) (hy : s.reg y = .scalar vy) :
    (rArith (F := F) ar x y dst).Runs s (s.put dst (.scalar (ar.eval vx vy))) 1 s.size := by
  have st : (rArith (F := F) ar x y dst).machine.step ((rArith ar x y dst).state (rArith ar x y dst).first s) =
      some ((rArith ar x y dst).state (1 : Fin 2) (s.put dst (.scalar (ar.eval vx vy)))) := by
    simp [rArith, Routine.machine, Routine.state, PointerMachine.step, hx, hy, Store.put]
  exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl (by simp [Routine.state, Store.size, Store.put])⟩

theorem rRead_runs (s : Store R F) (base : Fin R) (f : Fin F) (dst : Fin R)
    {a : ℕ} {row : Fin F → Word} (hp : s.reg base = .ptr a) (hl : s.heap.lookup a = some row) :
    (rRead base f dst).Runs s (s.put dst (row f)) 1 s.size := by
  have st : (rRead base f dst).machine.step ((rRead base f dst).state (rRead base f dst).first s) =
      some ((rRead base f dst).state (1 : Fin 2) (s.put dst (row f))) := by
    simp [rRead, Routine.machine, Routine.state, PointerMachine.step, hp, hl, Store.put]
  exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl (by simp [Routine.state, Store.size, Store.put])⟩

theorem rWrite_runs (s : Store R F) (base : Fin R) (f : Fin F) (src : Fin R)
    {a : ℕ} {row : Fin F → Word} (hp : s.reg base = .ptr a) (hl : s.heap.lookup a = some row) :
    (rWrite base f src).Runs s
      ⟨s.reg, s.heap.insert a (Function.update row f (s.reg src))⟩ 1 s.size := by
  have hmem : a ∈ s.heap.keys := Finmap.mem_of_lookup_eq_some hl
  have st : (rWrite base f src).machine.step ((rWrite base f src).state (rWrite base f src).first s) =
      some ((rWrite base f src).state (1 : Fin 2) ⟨s.reg, s.heap.insert a (Function.update row f (s.reg src))⟩) := by
    simp [rWrite, Routine.machine, Routine.state, PointerMachine.step, hp, hl]
  exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl (by
    change max s.heap.keys.card (s.heap.insert a _).keys.card ≤ s.heap.keys.card
    rw [keys_insert_card_of_mem _ hmem, max_self])⟩

theorem rAlloc_runs (s : Store R F) (dst : Fin R) :
    let a := s.heap.keys.sup Nat.succ
    (rAlloc (F := F) dst).Runs s ⟨Function.update s.reg dst (.ptr a), s.heap.insert a (fun _ => .nil)⟩
      1 (s.size + 1) := by
  dsimp only
  let a := s.heap.keys.sup Nat.succ
  have fresh : a ∉ s.heap.keys := fresh_notMem s.heap
  have st : (rAlloc (F := F) dst).machine.step ((rAlloc dst).state (rAlloc dst).first s) =
      some ((rAlloc dst).state (1 : Fin 2) ⟨Function.update s.reg dst (.ptr a), s.heap.insert a (fun _ => .nil)⟩) := rfl
  exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl (by
    change max s.heap.keys.card (s.heap.insert a _).keys.card ≤ s.heap.keys.card + 1
    rw [keys_insert_card_of_notMem _ fresh]; omega)⟩

theorem rFree_runs (s : Store R F) (p : Fin R) {a : ℕ} (hp : s.reg p = .ptr a) (hl : a ∈ s.heap) :
    (rFree (F := F) p).Runs s ⟨s.reg, s.heap.erase a⟩ 1 s.size := by
  have st : (rFree (F := F) p).machine.step ((rFree p).state (rFree p).first s) =
      some ((rFree p).state (1 : Fin 2) ⟨s.reg, s.heap.erase a⟩) := by
    simp [rFree, Routine.machine, Routine.state, PointerMachine.step, hp, hl]
  exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl (max_le le_rfl (keys_erase_card_le s.heap a))⟩

/-- Sequence a list of routines using `g` as the jump guard register. -/
def seqList (g : Fin R) : List (Routine R F) → Routine R F
  | [] => .skip R F
  | [P] => P
  | P :: Ps => .seq g P (seqList g Ps)

def ifEq (x y : Fin R) (P Q : Routine R F) : Routine R F :=
  .branch (.equal x y) P Q

def ifLt (x y : Fin R) (P Q : Routine R F) : Routine R F :=
  .branch (.less x y) P Q

theorem ifEq_true {x y : Fin R} {P Q : Routine R F} {s t : Store R F} {k p : ℕ}
    (heq : s.reg x = s.reg y) (run : P.Runs s t k p) :
    (ifEq x y P Q).Runs s t (k + 1) (max s.size p) :=
  Routine.branch_runs (c := .equal x y) (b := true)
    (by simp [Comparison.target, heq]) run

theorem ifEq_false {x y : Fin R} {P Q : Routine R F} {s t : Store R F} {k p : ℕ}
    (hne : s.reg x ≠ s.reg y) (run : Q.Runs s t k p) :
    (ifEq x y P Q).Runs s t (k + 1) (max s.size p) :=
  Routine.branch_runs (c := .equal x y) (b := false)
    (by simp [Comparison.target, hne]) run

theorem ifLt_runs {x y : Fin R} {P Q : Routine R F} {s t : Store R F} {vx vy : ℝ} {k p : ℕ}
    (hx : s.reg x = .scalar vx) (hy : s.reg y = .scalar vy)
    (run : (if decide (vx < vy) then P else Q).Runs s t k p) :
    (ifLt x y P Q).Runs s t (k + 1) (max s.size p) :=
  Routine.branch_runs (c := .less x y) (b := decide (vx < vy))
    (by simp [Comparison.target, hx, hy]) run

end Combinators

/-! ### Reusable linked-list routines at `F = 10` -/

/-- A singly-linked spine of rows along field `nextF`, disjoint from everything else. -/
def Spine (nextF : Fin 10) (h : Rows 10) : Word → List ℕ → Prop
  | w, [] => w = .nil
  | w, a :: rest =>
    w = .ptr a ∧ ∃ row, h.lookup a = some row ∧ Spine nextF h (row nextF) rest

theorem Spine.mono {nextF : Fin 10} {h1 h2 : Rows 10} {w : Word} {as_ : List ℕ}
    (hs : Spine nextF h1 w as_) (heq : ∀ a ∈ as_, h2.lookup a = h1.lookup a) :
    Spine nextF h2 w as_ := by
  induction as_ generalizing w with
  | nil => exact hs
  | cons a rest ih =>
    obtain ⟨rfl, row, lk, tail⟩ := hs
    exact ⟨rfl, row, (heq a (.head _)).trans lk, ih tail (fun b hb => heq b (.tail _ hb))⟩

theorem Spine.mem_keys {nextF : Fin 10} {h : Rows 10} {w : Word} {as_ : List ℕ}
    (hs : Spine nextF h w as_) : ∀ a ∈ as_, a ∈ h.keys := by
  induction as_ generalizing w with
  | nil => intro _ hm; cases hm
  | cons a rest ih =>
    obtain ⟨_, row, lk, tail⟩ := hs
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hrest
    · exact Finmap.mem_of_lookup_eq_some lk
    · exact ih tail b hrest

theorem packet10_to_spine {d : JoinDelete.Physical.Directory} {h : Rows 10} {w : Word}
    {ps : List Point} {as_ : List ℕ} (hp : Packet10 d h w ps as_) :
    Spine 1 h w as_ := by
  induction ps generalizing w as_ with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons p ps ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest =>
      obtain ⟨rfl, row, lk, _, tail⟩ := hp
      exact ⟨rfl, row, lk, ih tail⟩

theorem reportPacket10_to_spine {d : JoinDelete.Physical.Directory} {h : Rows 10}
    {loc : Merger.LocatorTable} {w : Word} {ps : List Point} {as_ : List ℕ}
    (hp : ReportPacket10 d h loc w ps as_) :
    Spine 1 h w as_ := by
  induction ps generalizing w as_ with
  | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
  | cons p ps ih =>
    cases as_ with
    | nil => exact hp.elim
    | cons a rest =>
      obtain ⟨rfl, row, lk, _, _, tail⟩ := hp
      exact ⟨rfl, row, lk, ih tail⟩

/-- Release every cell on a singly-linked spine along `nextF`, starting from `rCur`
using scratch registers `rTmp`, `rNil`. Zero allocations (`peak = s.size`). -/
def freeSpine {R : ℕ} (nextF : Fin 10) (rCur rTmp rNil : Fin R) : Routine R 10 :=
  .seq rNil (rClear rNil)
    (repeatWhileNeq rCur rNil rNil
      (seqList rNil [rRead rCur nextF rTmp, rFree rCur, rCopy rTmp rCur]))

theorem freeSpine_runs {R : ℕ} (nextF : Fin 10) (rCur rTmp rNil : Fin R)
    (hne1 : rCur ≠ rTmp) (hne2 : rCur ≠ rNil) (hne3 : rTmp ≠ rNil)
    {s : Store R 10} {cells frame : Rows 10} {as_ : List ℕ}
    (hheap : s.heap = cells ∪ frame) (hdis : cells.Disjoint frame)
    (hkeys : cells.keys = as_.toFinset) (hnd : as_.Nodup)
    (hsp : Spine nextF cells (s.reg rCur) as_) :
    ∃ t : Store R 10,
      (freeSpine nextF rCur rTmp rNil).Runs s t (7 * as_.length + 3) s.size ∧
      t.heap = frame ∧
      t.reg rCur = .nil ∧
      t.reg rNil = .nil ∧
      ∀ r : Fin R, r ≠ rCur → r ≠ rTmp → r ≠ rNil → t.reg r = s.reg r := by
  let body := seqList rNil [rRead rCur nextF rTmp, rFree rCur, rCopy rTmp rCur]
  let loop := repeatWhileNeq rCur rNil rNil body
  -- Step 1: clear rNil
  have st0 := rClear_runs s rNil
  let s0 := s.put rNil .nil
  have hcur0 : s0.reg rCur = s.reg rCur := by simp [s0, Store.put, Function.update_of_ne hne2]
  have hnil0 : s0.reg rNil = .nil := by simp [s0, Store.put]
  -- Loop induction
  have hloop : ∀ (as_ : List ℕ) (st : Store R 10) (cells : Rows 10),
      st.heap = cells ∪ frame → cells.Disjoint frame →
      cells.keys = as_.toFinset → as_.Nodup →
      Spine nextF cells (st.reg rCur) as_ →
      st.reg rNil = .nil →
      ∃ t : Store R 10,
        loop.Runs st t (7 * as_.length + 1) st.size ∧
        t.heap = frame ∧ t.reg rCur = .nil ∧ t.reg rNil = .nil ∧
        ∀ r : Fin R, r ≠ rCur → r ≠ rTmp → r ≠ rNil → t.reg r = st.reg r := by
    intro as_
    induction as_ with
    | nil =>
      intro st cells hh hd hk _ hsp hn
      have hempty : cells = ∅ := by
        apply Finmap.ext_lookup
        intro i
        have : i ∉ cells.keys := by rw [hk]; simp
        exact Finmap.lookup_eq_none.mpr (fun m => this (Finmap.mem_keys.mpr m))
      have hh' : st.heap = frame := by rw [hh, hempty]; ext i; simp
      have hc : st.reg rCur = .nil := hsp
      exact ⟨st, whileNeq_done (hc.trans hn.symm), hh', hc, hn, fun _ _ _ _ => rfl⟩
    | cons a rest ih =>
      intro st cells hh hd hk hnd hsp hn
      obtain ⟨hnotin, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨hptr, row, lk, tail⟩ := hsp
      have haCells : a ∈ cells := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lk)
      have haFrame : a ∉ frame := fun m => hd a haCells m
      have lkS : st.heap.lookup a = some row := by rw [hh, Finmap.lookup_union_left haCells]; exact lk
      have haSt : a ∈ st.heap := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lkS)
      have hne : st.reg rCur ≠ st.reg rNil := by rw [hptr, hn]; simp
      -- Execute body: read, free, copy
      have b1 := rRead_runs st rCur nextF rTmp hptr lkS
      let st1 := st.put rTmp (row nextF)
      have hcur1 : st1.reg rCur = .ptr a := by simp [st1, Store.put, Function.update_of_ne hne1, hptr]
      have b2 := rFree_runs st1 rCur hcur1 haSt
      let st2 : Store R 10 := ⟨st1.reg, st1.heap.erase a⟩
      have b3 := rCopy_runs st2 rTmp rCur
      let st3 := st2.put rCur (st2.reg rTmp)
      have hbody : body.Runs st st3 5 st.size := by
        have h12 := Routine.seq_runs rNil b2 b3
        have h012 := Routine.seq_runs rNil b1 h12
        have hsz : st2.size ≤ st.size := keys_erase_card_le st.heap a
        have hsz1 : st1.size = st.size := rfl
        exact h012.mono (by omega) (by omega)
      -- State properties at st3
      let cells' := cells.erase a
      have hh3 : st3.heap = cells' ∪ frame := by
        change st.heap.erase a = cells.erase a ∪ frame
        rw [hh, rows_erase_union haFrame]
      have hd3 : cells'.Disjoint frame := rows_disjoint_erase_left hd
      have hk3 : cells'.keys = rest.toFinset := by
        rw [Finmap.keys_erase, hk, List.toFinset_cons, Finset.erase_insert (by simpa using hnotin)]
      have hcur3 : st3.reg rCur = row nextF := by
        simp [st3, st2, st1, Store.put]
      have hnil3 : st3.reg rNil = .nil := by
        simp [st3, st2, st1, Store.put, Function.update_of_ne hne2.symm, Function.update_of_ne hne3.symm, hn]
      have hsp3 : Spine nextF cells' (st3.reg rCur) rest := by
        rw [hcur3]
        apply tail.mono
        intro b hb
        have hneba : b ≠ a := fun eq => hnotin (eq ▸ hb)
        exact Finmap.lookup_erase_ne hneba
      obtain ⟨t, rrest, htHeap, htCur, htNil, htRegs⟩ := ih st3 cells' hh3 hd3 hk3 hnd' hsp3 hnil3
      have hsz3 : st3.size ≤ st.size := keys_erase_card_le st.heap a
      have hfull := whileNeq_step (g := rNil) hne hbody rrest
      refine ⟨t, hfull.mono (by simp only [List.length_cons]; omega) (by omega), htHeap, htCur, htNil, ?_⟩
      intro r hr1 hr2 hr3
      rw [htRegs r hr1 hr2 hr3]
      simp [st3, st2, st1, Store.put, Function.update_of_ne hr1, Function.update_of_ne hr2]
  obtain ⟨t, rloop, htHeap, htCur, htNil, htRegs⟩ := hloop as_ s0 cells hheap hdis hkeys hnd (hcur0.symm ▸ hsp) hnil0
  refine ⟨t, (Routine.seq_runs rNil st0 rloop).mono (by omega) (by simp [s0, Store.size, Store.put]),
    htHeap, htCur, htNil, ?_⟩
  intro r hr1 hr2 hr3
  rw [htRegs r hr1 hr2 hr3]
  simp [s0, Store.put, Function.update_of_ne hr3]

/-- Reverse a singly-linked list in-place along field `nextF`.
Input head in `rCur`, output head in `rPrev`. Scratch `rNext`, `rNil`. Zero allocations. -/
def reverseSpine {R : ℕ} (nextF : Fin 10) (rCur rPrev rNext rNil : Fin R) : Routine R 10 :=
  seqList rNil [
    rClear rNil,
    rClear rPrev,
    repeatWhileNeq rCur rNil rNil (seqList rNil [
      rRead rCur nextF rNext,
      rWrite rCur nextF rPrev,
      rCopy rCur rPrev,
      rCopy rNext rCur
    ])
  ]

theorem reverseSpine_runs {R : ℕ} (nextF : Fin 10) (rCur rPrev rNext rNil : Fin R)
    (h12 : rCur ≠ rPrev) (h13 : rCur ≠ rNext) (h14 : rCur ≠ rNil)
    (h23 : rPrev ≠ rNext) (h24 : rPrev ≠ rNil) (h34 : rNext ≠ rNil)
    {s : Store R 10} {cells frame : Rows 10} {as_ : List ℕ}
    (hheap : s.heap = cells ∪ frame) (hdis : cells.Disjoint frame)
    (hkeys : cells.keys = as_.toFinset) (hnd : as_.Nodup)
    (hsp : Spine nextF cells (s.reg rCur) as_) :
    ∃ t cells',
      (reverseSpine nextF rCur rPrev rNext rNil).Runs s t (9 * as_.length + 5) s.size ∧
      t.heap = cells' ∪ frame ∧ cells'.Disjoint frame ∧
      cells'.keys = cells.keys ∧
      Spine nextF cells' (t.reg rPrev) as_.reverse ∧
      (∀ a row, cells.lookup a = some row →
        ∃ row', cells'.lookup a = some row' ∧ ∀ f : Fin 10, f ≠ nextF → row' f = row f) ∧
      t.reg rCur = .nil ∧ t.reg rNil = .nil ∧
      ∀ r : Fin R, r ≠ rCur → r ≠ rPrev → r ≠ rNext → r ≠ rNil → t.reg r = s.reg r := by
  let body := seqList rNil [
    rRead rCur nextF rNext,
    rWrite rCur nextF rPrev,
    rCopy rCur rPrev,
    rCopy rNext rCur
  ]
  let loop := repeatWhileNeq rCur rNil rNil body
  -- Generalized loop invariant: remaining `rem`, already reversed `acc`
  have hloop : ∀ (rem acc : List ℕ) (st : Store R 10) (cRem cAcc : Rows 10),
      st.heap = (cRem ∪ cAcc) ∪ frame →
      cRem.Disjoint cAcc → cRem.Disjoint frame → cAcc.Disjoint frame →
      cRem.keys = rem.toFinset → cAcc.keys = acc.toFinset →
      rem.Nodup → acc.Nodup →
      Spine nextF cRem (st.reg rCur) rem →
      Spine nextF cAcc (st.reg rPrev) acc →
      st.reg rNil = .nil →
      ∃ t cOut,
        loop.Runs st t (9 * rem.length + 1) st.size ∧
        t.heap = cOut ∪ frame ∧ cOut.Disjoint frame ∧
        cOut.keys = (cRem ∪ cAcc).keys ∧
        Spine nextF cOut (t.reg rPrev) (rem.reverse ++ acc) ∧
        (∀ a row, (cRem ∪ cAcc).lookup a = some row →
          ∃ row', cOut.lookup a = some row' ∧ ∀ f : Fin 10, f ≠ nextF → row' f = row f) ∧
        t.reg rCur = .nil ∧ t.reg rNil = .nil ∧
        ∀ r : Fin R, r ≠ rCur → r ≠ rPrev → r ≠ rNext → r ≠ rNil → t.reg r = st.reg r := by
    intro rem
    induction rem with
    | nil =>
      intro acc st cRem cAcc hh dRA dRF dAF hkR hkA _ _ spR spA hn
      have hRE : cRem = ∅ := by
        apply Finmap.ext_lookup; intro i
        have : i ∉ cRem.keys := by rw [hkR]; simp
        exact Finmap.lookup_eq_none.mpr (fun m => this (Finmap.mem_keys.mpr m))
      have hc : st.reg rCur = .nil := spR
      have hu : cRem ∪ cAcc = cAcc := by rw [hRE]; ext i; simp
      refine ⟨st, cAcc, whileNeq_done (hc.trans hn.symm), by rwa [hu] at hh, dAF,
        by rw [hu], by simpa using spA, ?_, hc, hn, fun _ _ _ _ _ => rfl⟩
      intro a row lk; rw [hu] at lk; exact ⟨row, lk, fun _ _ => rfl⟩
    | cons a rest ih =>
      intro acc st cRem cAcc hh dRA dRF dAF hkR hkA ndR ndA spR spA hn
      obtain ⟨hnotin, ndR'⟩ := List.nodup_cons.mp ndR
      obtain ⟨hptr, row, lk, tail⟩ := spR
      have haR : a ∈ cRem := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lk)
      have haA : a ∉ cAcc := fun m => dRA a haR m
      have haF : a ∉ frame := fun m => dRF a haR m
      have lkS : st.heap.lookup a = some row := by
        rw [hh, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl haR)),
          Finmap.lookup_union_left haR]; exact lk
      have hne : st.reg rCur ≠ st.reg rNil := by rw [hptr, hn]; simp
      -- Step body
      have b1 := rRead_runs st rCur nextF rNext hptr lkS
      let st1 := st.put rNext (row nextF)
      have hcur1 : st1.reg rCur = .ptr a := by simp [st1, Store.put, Function.update_of_ne h13, hptr]
      have b2 := rWrite_runs st1 rCur nextF rPrev hcur1 lkS
      let newRow := Function.update row nextF (st1.reg rPrev)
      let st2 : Store R 10 := ⟨st1.reg, st1.heap.insert a newRow⟩
      have b3 := rCopy_runs st2 rCur rPrev
      let st3 := st2.put rPrev (st2.reg rCur)
      have b4 := rCopy_runs st3 rNext rCur
      let st4 := st3.put rCur (st3.reg rNext)
      have hsz2 : st2.size = st.size := keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some lkS)
      have hbody : body.Runs st st4 7 st.size := by
        have r34 := Routine.seq_runs rNil b3 b4
        have r234 := Routine.seq_runs rNil b2 r34
        have r1234 := Routine.seq_runs rNil b1 r234
        exact r1234.mono (by omega) (by
          have h1 : st1.size = st.size := rfl
          have h3 : st3.size = st2.size := rfl
          omega)
      -- Split cRem' and cAcc'
      let cRem' := cRem.erase a
      let cAcc' := cAcc.insert a newRow
      have dRA' : cRem'.Disjoint cAcc' := by
        intro i hi1 hi2
        obtain ⟨hneia, hiR⟩ := Finmap.mem_erase.mp hi1
        rcases Finmap.mem_insert.mp hi2 with rfl | hiA
        · exact hneia rfl
        · exact dRA i hiR hiA
      have dRF' : cRem'.Disjoint frame := rows_disjoint_erase_left dRF
      have dAF' : cAcc'.Disjoint frame := rows_disjoint_insert_left dAF haF
      have hh4 : st4.heap = (cRem' ∪ cAcc') ∪ frame := by
        change st.heap.insert a newRow = (cRem.erase a ∪ cAcc.insert a newRow) ∪ frame
        rw [hh]
        apply Finmap.ext_lookup; intro i
        by_cases eq : i = a
        · subst eq
          have hne_ : i ∉ cRem.erase i := Finmap.notMem_erase_self
          have hm : i ∈ cRem.erase i ∪ cAcc.insert i newRow :=
            Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))
          rw [Finmap.lookup_insert, Finmap.lookup_union_left hm,
            Finmap.lookup_union_right hne_, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ eq]
          by_cases hiR : i ∈ cRem
          · have hm1 : i ∈ cRem.erase a := Finmap.mem_erase.mpr ⟨eq, hiR⟩
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hiR)),
              Finmap.lookup_union_left hiR,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hm1)),
              Finmap.lookup_union_left hm1, Finmap.lookup_erase_ne eq]
          · have hn1 : i ∉ cRem.erase a := fun m => hiR (Finmap.mem_erase.mp m).2
            by_cases hiA : i ∈ cAcc
            · have hm2 : i ∈ cAcc.insert a newRow := Finmap.mem_insert.mpr (.inr hiA)
              rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hiA)),
                Finmap.lookup_union_right hiR,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hm2)),
                Finmap.lookup_union_right hn1, Finmap.lookup_insert_of_ne _ eq]
            · have hn2 : i ∉ cAcc.insert a newRow := fun m => (Finmap.mem_insert.mp m).elim eq hiA
              have hnu1 : i ∉ cRem ∪ cAcc := fun m => (Finmap.mem_union.mp m).elim hiR hiA
              have hnu2 : i ∉ cRem.erase a ∪ cAcc.insert a newRow := fun m => (Finmap.mem_union.mp m).elim hn1 hn2
              rw [Finmap.lookup_union_right hnu1, Finmap.lookup_union_right hnu2]
      have hkR' : cRem'.keys = rest.toFinset := by
        rw [Finmap.keys_erase, hkR, List.toFinset_cons, Finset.erase_insert (by simpa using hnotin)]
      have hkA' : cAcc'.keys = (a :: acc).toFinset := by
        rw [keys_insert_eq, hkA, List.toFinset_cons]
      have haNotAcc : a ∉ acc := fun m => haA (Finmap.mem_keys.mp (hkA ▸ List.mem_toFinset.mpr m))
      have ndA' : (a :: acc).Nodup := List.nodup_cons.mpr ⟨haNotAcc, ndA⟩
      have hcur4 : st4.reg rCur = row nextF := by
        simp [st4, st3, st2, st1, Store.put, Function.update_of_ne h23.symm]
      have hprev4 : st4.reg rPrev = .ptr a := by
        simp [st4, st3, st2, st1, Store.put, Function.update_of_ne h12.symm, Function.update_of_ne h13, hptr]
      have hnil4 : st4.reg rNil = .nil := by
        simp [st4, st3, st2, st1, Store.put, Function.update_of_ne h14.symm,
          Function.update_of_ne h24.symm, Function.update_of_ne h34.symm, hn]
      have hnewF : newRow nextF = st.reg rPrev := by
        simp [newRow, st1, Store.put, Function.update_of_ne h23]
      have spR' : Spine nextF cRem' (st4.reg rCur) rest := by
        rw [hcur4]
        apply tail.mono
        intro b hb
        exact Finmap.lookup_erase_ne (fun eq => hnotin (eq ▸ hb))
      have spA' : Spine nextF cAcc' (st4.reg rPrev) (a :: acc) := by
        refine ⟨hprev4, newRow, Finmap.lookup_insert _, ?_⟩
        rw [hnewF]
        apply spA.mono
        intro b hb
        have hneb : b ≠ a := fun eq => haNotAcc (eq ▸ hb)
        exact Finmap.lookup_insert_of_ne _ hneb
      obtain ⟨t, cOut, rrest, htHeap, htDis, htKeys, htSp, htPres, htCur, htNil, htRegs⟩ :=
        ih (a :: acc) st4 cRem' cAcc' hh4 dRA' dRF' dAF' hkR' hkA' ndR' ndA' spR' spA' hnil4
      have hkeysEq : (cRem' ∪ cAcc').keys = (cRem ∪ cAcc).keys := by
        rw [Finmap.keys_union, Finmap.keys_union, hkR', hkA', hkR, hkA]
        ext i; simp
      have hsz4 : st4.size = st.size := hsz2
      have hfull := whileNeq_step (g := rNil) hne hbody rrest
      refine ⟨t, cOut, hfull.mono (by simp only [List.length_cons]; omega) (by rw [hsz4]; simp), htHeap, htDis,
        htKeys.trans hkeysEq, by simpa [List.reverse_cons, List.append_assoc] using htSp, ?_,
        htCur, htNil, ?_⟩
      · intro i r0 lk0
        by_cases eq : i = a
        · subst eq
          have hr0 : r0 = row := Option.some.inj (lk0.symm.trans (by rw [Finmap.lookup_union_left haR]; exact lk))
          subst hr0
          have lkn : (cRem' ∪ cAcc').lookup i = some newRow := by
            rw [Finmap.lookup_union_right Finmap.notMem_erase_self, Finmap.lookup_insert]
          obtain ⟨r', lkr', hfr'⟩ := htPres i newRow lkn
          exact ⟨r', lkr', fun f hf => (hfr' f hf).trans (by simp [newRow, Function.update_of_ne hf])⟩
        · have lkn : (cRem' ∪ cAcc').lookup i = some r0 := by
            by_cases hiR : i ∈ cRem
            · rw [Finmap.lookup_union_left hiR] at lk0
              rw [Finmap.lookup_union_left (Finmap.mem_erase.mpr ⟨eq, hiR⟩),
                Finmap.lookup_erase_ne eq]; exact lk0
            · rw [Finmap.lookup_union_right hiR] at lk0
              rw [Finmap.lookup_union_right (fun m => hiR (Finmap.mem_erase.mp m).2),
                Finmap.lookup_insert_of_ne _ eq]; exact lk0
          exact htPres i r0 lkn
      · intro r hr1 hr2 hr3 hr4
        rw [htRegs r hr1 hr2 hr3 hr4]
        simp [st4, st3, st2, st1, Store.put, Function.update_of_ne hr1,
          Function.update_of_ne hr2, Function.update_of_ne hr3]
  -- Initial setup: rClear rNil, rClear rPrev
  have p1 := rClear_runs s rNil
  let s1 := s.put rNil .nil
  have p2 := rClear_runs s1 rPrev
  let s2 := s1.put rPrev .nil
  have hcur2 : s2.reg rCur = s.reg rCur := by
    simp [s2, s1, Store.put, Function.update_of_ne h12, Function.update_of_ne h14]
  have hprev2 : s2.reg rPrev = .nil := by simp [s2, Store.put]
  have hnil2 : s2.reg rNil = .nil := by simp [s2, s1, Store.put, Function.update_of_ne h24.symm]
  have hh2 : s2.heap = (cells ∪ ∅) ∪ frame := by
    change s.heap = _; rw [hheap]; congr 1; ext i; simp
  obtain ⟨t, cOut, rloop, htHeap, htDis, htKeys, htSp, htPres, htCur, htNil, htRegs⟩ :=
    hloop as_ [] s2 cells ∅ hh2 (by intro i _ h; exact (Finmap.notMem_empty h).elim) hdis
      (by intro i h _; exact (Finmap.notMem_empty h).elim) hkeys (by simp) hnd List.nodup_nil
      (hcur2.symm ▸ hsp) hprev2 hnil2
  have hfull := Routine.seq_runs rNil p1 (Routine.seq_runs rNil p2 rloop)
  have hsz2 : s2.size = s.size := rfl
  refine ⟨t, cOut, hfull.mono (by omega) (by simp [s2, s1, Store.size, Store.put]),
    htHeap, htDis, by simpa using htKeys, by simpa using htSp, ?_, htCur, htNil, ?_⟩
  · intro a row lk
    exact htPres a row (by simpa using lk)
  · intro r hr1 hr2 hr3 hr4
    rw [htRegs r hr1 hr2 hr3 hr4]
    simp [s2, s1, Store.put, Function.update_of_ne hr2, Function.update_of_ne hr4]

end DCH.Unified.JoinDelete
