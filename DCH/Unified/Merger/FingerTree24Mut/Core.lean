module

public import DCH.Unified.Merger.FingerTree24
public import DCH.Machine.Loop
import Mathlib.Tactic

/-! Mutable node-oriented level-linked `(2,4)`-finger-tree at uniform field
width `F = 10` (Paper Theorem 20, Part 1: true `O(1)` amortized `insertAfter`,
`insertBefore`, `deleteItem` with real hardware `.release`, and true
`O(1 + log d)` `fingerSearch`).

### Record schema (`F = 10`, matching `FingerTree24` fields `0..9`):
- **Item record** (one per stored `(key, payload)`):
  `0 = prevItem` (self-loop at leftmost item), `1 = nextItem` (`.nil` at rightmost),
  `2 = hostNode` (pointer to the tree node currently hosting this item),
  `3..6 = .nil`, `7 = .scalar key`, `8 = .scalar key`, `9 = payload`.
- **Tree node record** (`1..3` items; degree `= #items + 1 ∈ {2, 3, 4}`):
  `0 = prev` (self-loop at leftmost node of its level), `1 = next` (`.nil` at rightmost),
  `2 = parent` (self-loop at root),
  `3..6 = c0..c3` (`.nil` at bottom height `0`; `2..4` child pointers at height `> 0`),
  `7..9 = item0..item2` (`1..3` pointers to item records, `.nil` for unused slots).

Surviving item records never move or change address across insertions and deletions.
`Tree24Rep` implies both `FingerTree24.Rep` and `FingerTree24.LevelsReclaimable`
directly with zero adapter, and satisfies `owned.keys.card ≤ 2 * xs.length`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24Mut

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open DCH.Unified.Merger.FingerTree24
open scoped Classical

/-! ### Section 1: Registers, fields, disjoint-heap helpers, and `Step` DSL -/

abbrev R : ℕ := 24
abbrev Store24 := Store R 10
abbrev Prog24 := Routine R 10

def item0Field : Fields := lowField
def item1Field : Fields := highField
def item2Field : Fields := payloadField

/-- Primary public I/O registers (`0..3`) plus fixed control registers (`22..23`). -/
def rRoot  : Fin R := 0
def rItem  : Fin R := 1
def rKey   : Fin R := 2
def rPay   : Fin R := 3
def rNull  : Fin R := 22
def rGuard : Fin R := 23

/-- Auxiliary working registers (`4..21`). -/
def reg4  : Fin R := 4
def reg5  : Fin R := 5
def reg6  : Fin R := 6
def reg7  : Fin R := 7
def reg8  : Fin R := 8
def reg9  : Fin R := 9
def reg10 : Fin R := 10
def reg11 : Fin R := 11
def reg12 : Fin R := 12
def reg13 : Fin R := 13
def reg14 : Fin R := 14
def reg15 : Fin R := 15
def reg16 : Fin R := 16
def reg17 : Fin R := 17
def reg18 : Fin R := 18
def reg19 : Fin R := 19
def reg20 : Fin R := 20
def reg21 : Fin R := 21

/-! #### Disjoint-heap framing helpers -/

theorem rows_disjoint_iff_keys {F : ℕ} {h1 h2 : HeapFrame.Rows F} :
    h1.Disjoint h2 ↔ Disjoint h1.keys h2.keys := by
  rw [Finset.disjoint_left]
  constructor
  · intro h i hi1 hi2
    exact h i (Finmap.mem_keys.mp hi1) (Finmap.mem_keys.mp hi2)
  · intro h i hi1 hi2
    exact h (Finmap.mem_keys.mpr hi1) (Finmap.mem_keys.mpr hi2)

theorem rows_union_card {F : ℕ} {h1 h2 : HeapFrame.Rows F} (h : h1.Disjoint h2) :
    (h1 ∪ h2).keys.card = h1.keys.card + h2.keys.card := by
  rw [Finmap.keys_union, Finset.card_union_of_disjoint (rows_disjoint_iff_keys.mp h)]

theorem rows_insert_union {F : ℕ} {h1 h2 : HeapFrame.Rows F} {a : ℕ} {row : Fin F → Word}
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

theorem rows_erase_union {F : ℕ} {h1 h2 : HeapFrame.Rows F} {a : ℕ} (ha : a ∉ h2) :
    (h1 ∪ h2).erase a = h1.erase a ∪ h2 := by
  apply Finmap.ext_lookup
  intro i
  by_cases eq : i = a
  · subst eq
    have hn : i ∉ h1.erase i := Finmap.notMem_erase_self
    rw [Finmap.lookup_erase, Finmap.lookup_union_right hn, Finmap.lookup_eq_none.mpr ha]
  · rw [Finmap.lookup_erase_ne eq]
    by_cases hi1 : i ∈ h1
    · have hm : i ∈ h1.erase a := Finmap.mem_erase.mpr ⟨eq, hi1⟩
      rw [Finmap.lookup_union_left hi1, Finmap.lookup_union_left hm, Finmap.lookup_erase_ne eq]
    · have hn : i ∉ h1.erase a := fun m => hi1 (Finmap.mem_erase.mp m).2
      rw [Finmap.lookup_union_right hi1, Finmap.lookup_union_right hn]

theorem rows_disjoint_insert_left {F : ℕ} {h1 h2 : HeapFrame.Rows F} {a : ℕ} {row : Fin F → Word}
    (hd : h1.Disjoint h2) (ha : a ∉ h2) : (h1.insert a row).Disjoint h2 := by
  intro i hi1 hi2
  rcases Finmap.mem_insert.mp hi1 with rfl | hmem
  · exact ha hi2
  · exact hd i hmem hi2

theorem rows_disjoint_erase_left {F : ℕ} {h1 h2 : HeapFrame.Rows F} {a : ℕ}
    (hd : h1.Disjoint h2) : (h1.erase a).Disjoint h2 := by
  intro i hi1 hi2
  exact hd i (Finmap.mem_erase.mp hi1).2 hi2

theorem fresh_notMem {F : ℕ} (h : HeapFrame.Rows F) : h.keys.sup Nat.succ ∉ h.keys :=
  fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)

theorem fresh_notMem_heap {F : ℕ} (h : HeapFrame.Rows F) : h.keys.sup Nat.succ ∉ h :=
  fun hi => fresh_notMem h (Finmap.mem_keys.mpr hi)

theorem keys_insert_eq {F : ℕ} (h : HeapFrame.Rows F) (a : ℕ) (row : Fin F → Word) :
    (h.insert a row).keys = insert a h.keys := by
  ext i; simp [Finmap.mem_keys]

theorem keys_insert_card_of_mem {F : ℕ} {h : HeapFrame.Rows F} {a : ℕ} (row : Fin F → Word)
    (ha : a ∈ h.keys) : (h.insert a row).keys.card = h.keys.card := by
  rw [keys_insert_eq, Finset.insert_eq_of_mem ha]

theorem keys_insert_card_of_notMem {F : ℕ} {h : HeapFrame.Rows F} {a : ℕ} (row : Fin F → Word)
    (ha : a ∉ h.keys) : (h.insert a row).keys.card = h.keys.card + 1 := by
  rw [keys_insert_eq, Finset.card_insert_of_notMem ha]

theorem keys_erase_card_le {F : ℕ} (h : HeapFrame.Rows F) (a : ℕ) :
    (h.erase a).keys.card ≤ h.keys.card := by
  rw [Finmap.keys_erase]; exact Finset.card_erase_le

/-! #### Imperative micro-DSL (`Step`) compiling directly to `Routine` with real `.alloc` & `.release` -/

inductive Step (R F : ℕ) where
  | skip
  | clear (dst : Fin R)
  | const (v : ℝ) (dst : Fin R)
  | copy (src dst : Fin R)
  | read (base : Fin R) (f : Fin F) (dst : Fin R)
  | write (base : Fin R) (f : Fin F) (src : Fin R)
  | alloc (dst : Fin R)
  | free (p : Fin R)
  | seq (a b : Step R F)
  | ifEq (x y : Fin R) (a b : Step R F)
  | ifLt (x y : Fin R) (a b : Step R F)

def Step.exec {R F : ℕ} : Step R F → Store R F → Option (Store R F)
  | .skip, s => some s
  | .clear d, s => some (s.put d .nil)
  | .const v d, s => some (s.put d (.scalar v))
  | .copy x d, s => some (s.put d (s.reg x))
  | .read b f d, s => do
      let .ptr a := s.reg b | none
      let row ← s.heap.lookup a
      return s.put d (row f)
  | .write b f v, s => do
      let .ptr a := s.reg b | none
      let row ← s.heap.lookup a
      return { s with heap := s.heap.insert a (Function.update row f (s.reg v)) }
  | .alloc d, s =>
      let a := s.heap.keys.sup Nat.succ
      some ⟨Function.update s.reg d (.ptr a), s.heap.insert a (fun _ => .nil)⟩
  | .free p, s => do
      let .ptr a := s.reg p | none
      if a ∈ s.heap then some { s with heap := s.heap.erase a } else none
  | .seq a b, s => (a.exec s).bind b.exec
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.exec s else b.exec s
  | .ifLt x y a b, s => do
      let .scalar u := s.reg x | none
      let .scalar v := s.reg y | none
      if u < v then a.exec s else b.exec s

def Step.toRoutine {R F : ℕ} (g : Fin R) : Step R F → Routine R F
  | .skip => Routine.skip R F
  | .clear d => ⟨2, 0, fun i => if i = 0 then .clear d 1 else .halt⟩
  | .const v d => ⟨2, 0, fun i => if i = 0 then .constant v d 1 else .halt⟩
  | .copy x d => ⟨2, 0, fun i => if i = 0 then .copy x d 1 else .halt⟩
  | .read b f d => ⟨2, 0, fun i => if i = 0 then .read b f d 1 else .halt⟩
  | .write b f v => ⟨2, 0, fun i => if i = 0 then .write b f v 1 else .halt⟩
  | .alloc d => ⟨2, 0, fun i => if i = 0 then .alloc d 1 else .halt⟩
  | .free p => ⟨2, 0, fun i => if i = 0 then .release p 1 else .halt⟩
  | .seq a b => Routine.seq g (a.toRoutine g) (b.toRoutine g)
  | .ifEq x y a b => Routine.branch (.equal x y) (a.toRoutine g) (b.toRoutine g)
  | .ifLt x y a b => Routine.branch (.less x y) (a.toRoutine g) (b.toRoutine g)

def Step.cost {R F : ℕ} : Step R F → ℕ
  | .skip => 0
  | .clear _ | .const _ _ | .copy _ _ | .read _ _ _ | .write _ _ _ | .alloc _ | .free _ => 1
  | .seq a b => a.cost + 1 + b.cost
  | .ifEq _ _ a b | .ifLt _ _ a b => max a.cost b.cost + 1

def Step.allocs {R F : ℕ} : Step R F → ℕ
  | .alloc _ => 1
  | .seq a b => a.allocs + b.allocs
  | .ifEq _ _ a b | .ifLt _ _ a b => max a.allocs b.allocs
  | _ => 0

def Step.seqList {R F : ℕ} : List (Step R F) → Step R F
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (Step.seqList ps)

theorem Step.sound {R F : ℕ} (P : Step R F) (g : Fin R) {s t : Store R F}
    (ok : P.exec s = some t) :
    (P.toRoutine g).Runs s t P.cost (s.size + P.allocs) ∧ t.size ≤ s.size + P.allocs := by
  induction P generalizing s t with
  | skip =>
      obtain rfl := Option.some.inj ok
      exact ⟨Routine.skip_runs s, le_rfl⟩
  | clear d =>
      obtain rfl := Option.some.inj ok
      have st : (Step.clear (F := F) d |>.toRoutine g).machine.step
          ((Step.clear d |>.toRoutine g).state (0 : Fin 2) s) =
          some ((Step.clear d |>.toRoutine g).state (1 : Fin 2) (s.put d .nil)) := rfl
      exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl
        (by simp [Routine.state, Store.size, Store.put])⟩ |> fun hr => ⟨hr, le_rfl⟩
  | const v d =>
      obtain rfl := Option.some.inj ok
      have st : (Step.const (F := F) v d |>.toRoutine g).machine.step
          ((Step.const v d |>.toRoutine g).state (0 : Fin 2) s) =
          some ((Step.const v d |>.toRoutine g).state (1 : Fin 2) (s.put d (.scalar v))) := rfl
      exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl
        (by simp [Routine.state, Store.size, Store.put])⟩ |> fun hr => ⟨hr, le_rfl⟩
  | copy x d =>
      obtain rfl := Option.some.inj ok
      have st : (Step.copy (F := F) x d |>.toRoutine g).machine.step
          ((Step.copy x d |>.toRoutine g).state (0 : Fin 2) s) =
          some ((Step.copy x d |>.toRoutine g).state (1 : Fin 2) (s.put d (s.reg x))) := rfl
      exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl
        (by simp [Routine.state, Store.size, Store.put])⟩ |> fun hr => ⟨hr, le_rfl⟩
  | read b f d =>
      cases hb : s.reg b <;> simp [Step.exec, hb] at ok
      rename_i a
      cases hl : s.heap.lookup a <;> simp [hl] at ok
      rename_i row
      subst ok
      have st : (Step.read b f d |>.toRoutine g).machine.step
          ((Step.read b f d |>.toRoutine g).state (0 : Fin 2) s) =
          some ((Step.read b f d |>.toRoutine g).state (1 : Fin 2) (s.put d (row f))) := by
        simp [Step.toRoutine, Routine.machine, Routine.state, PointerMachine.step, hb, hl, Store.put]
      exact ⟨⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl
        (by simp [Routine.state, Store.size, Store.put])⟩, le_rfl⟩
  | write b f v =>
      cases hb : s.reg b <;> simp [Step.exec, hb] at ok
      rename_i a
      cases hl : s.heap.lookup a <;> simp [hl] at ok
      rename_i row
      subst ok
      have hmem : a ∈ s.heap.keys := Finmap.mem_of_lookup_eq_some hl
      have hsz : (s.heap.insert a (Function.update row f (s.reg v))).keys.card = s.size :=
        keys_insert_card_of_mem _ hmem
      have st : (Step.write b f v |>.toRoutine g).machine.step
          ((Step.write b f v |>.toRoutine g).state (0 : Fin 2) s) =
          some ((Step.write b f v |>.toRoutine g).state (1 : Fin 2)
            { s with heap := s.heap.insert a (Function.update row f (s.reg v)) }) := by
        simp [Step.toRoutine, Routine.machine, Routine.state, PointerMachine.step, hb, hl]
      exact ⟨⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl
        (by simp [Routine.state, Store.size, hsz, Step.allocs])⟩, by simp [Store.size, hsz, Step.allocs]⟩
  | alloc d =>
      obtain rfl := Option.some.inj ok
      let a := s.heap.keys.sup Nat.succ
      have hf : a ∉ s.heap.keys := fresh_notMem s.heap
      have hsz : (s.heap.insert a (fun _ => .nil)).keys.card = s.size + 1 :=
        keys_insert_card_of_notMem _ hf
      have st : (Step.alloc (F := F) d |>.toRoutine g).machine.step
          ((Step.alloc d |>.toRoutine g).state (0 : Fin 2) s) =
          some ((Step.alloc d |>.toRoutine g).state (1 : Fin 2)
            ⟨Function.update s.reg d (.ptr a), s.heap.insert a (fun _ => .nil)⟩) := rfl
      exact ⟨⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl
        (by simp [Routine.state, Store.size, hsz, Step.allocs])⟩,
        by change (s.heap.insert a (fun _ => .nil)).keys.card ≤ s.size + 1; omega⟩
  | free p =>
      cases hp : s.reg p <;> simp [Step.exec, hp] at ok
      rename_i a
      obtain ⟨hmem, rfl⟩ := ok
      have hle : (s.heap.keys.erase a).card ≤ s.heap.keys.card := Finset.card_erase_le
      have st : (Step.free (F := F) p |>.toRoutine g).machine.step
          ((Step.free p |>.toRoutine g).state (0 : Fin 2) s) =
          some ((Step.free p |>.toRoutine g).state (1 : Fin 2)
            { s with heap := s.heap.erase a }) := by
        simp [Step.toRoutine, Routine.machine, Routine.state, PointerMachine.step, hp, hmem]
      exact ⟨⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl
        (by simp [Routine.state, Store.size, Step.allocs]; exact hle)⟩,
        by simp [Store.size, Step.allocs]; exact hle⟩
  | seq a b iha ihb =>
      obtain ⟨u, ha, hb⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ra, sza⟩ := iha ha
      obtain ⟨rb, szb⟩ := ihb hb
      have rseq := Routine.seq_runs g ra rb
      refine ⟨rseq.mono le_rfl ?_, ?_⟩
      · simp only [Step.allocs, max_le_iff]; omega
      · simp only [Step.allocs]; omega
  | ifEq x y a b iha ihb =>
      by_cases hxy : s.reg x = s.reg y
      · simp [Step.exec, hxy] at ok
        obtain ⟨ra, sza⟩ := iha ok
        have br : (Comparison.equal x y).target s = some true := by
          simp [Comparison.target, hxy]
        have rbr := Routine.branch_runs (P := a.toRoutine g) (Q := b.toRoutine g) br ra
        refine ⟨rbr.mono (by simp [Step.cost]) (by simp only [Step.allocs, max_le_iff]; omega), ?_⟩
        simp only [Step.allocs]; omega
      · simp [Step.exec, hxy] at ok
        obtain ⟨rb, szb⟩ := ihb ok
        have br : (Comparison.equal x y).target s = some false := by
          simp [Comparison.target, hxy]
        have rbr := Routine.branch_runs (P := a.toRoutine g) (Q := b.toRoutine g) br rb
        refine ⟨rbr.mono (by simp [Step.cost]) (by simp only [Step.allocs, max_le_iff]; omega), ?_⟩
        simp only [Step.allocs]; omega
  | ifLt x y a b iha ihb =>
      cases hx : s.reg x <;> cases hy : s.reg y <;> simp [Step.exec, hx, hy] at ok
      rename_i vx vy
      by_cases hlt : vx < vy
      · simp [hlt] at ok
        obtain ⟨ra, sza⟩ := iha ok
        have br : (Comparison.less x y).target s = some true := by
          simp [Comparison.target, hx, hy, hlt]
        have rbr := Routine.branch_runs (P := a.toRoutine g) (Q := b.toRoutine g) br ra
        refine ⟨rbr.mono (by simp [Step.cost]) (by simp only [Step.allocs, max_le_iff]; omega), ?_⟩
        simp only [Step.allocs]; omega
      · simp [hlt] at ok
        obtain ⟨rb, szb⟩ := ihb ok
        have br : (Comparison.less x y).target s = some false := by
          simp [Comparison.target, hx, hy, hlt]
        have rbr := Routine.branch_runs (P := a.toRoutine g) (Q := b.toRoutine g) br rb
        refine ⟨rbr.mono (by simp [Step.cost]) (by simp only [Step.allocs, max_le_iff]; omega), ?_⟩
        simp only [Step.allocs]; omega

/-- While-not-equal loop: executes `body` while `s.reg x ≠ s.reg y`. -/
def repeatWhileNeq {R F : ℕ} (x y guardReg : Fin R) (body : Routine R F) : Routine R F where
  labels := body.labels + 2
  first := 0
  code := Fin.cases (.equal x y 1 body.first.succ.succ) (Fin.cases .halt (fun i =>
    match body.code i with
    | .halt => .equal guardReg guardReg 0 0
    | op => FingerTree.Code.Link.rename (fun z => z.succ.succ) op))

theorem whileNeq_done {R F : ℕ} {x y g : Fin R} {body : Routine R F} {s : Store R F}
    (heq : s.reg x = s.reg y) :
    (repeatWhileNeq x y g body).Runs s s 1 s.size := by
  let W := repeatWhileNeq x y g body
  have st : W.machine.step (W.state W.first s) = some (W.state (1 : Fin (body.labels + 2)) s) := by
    simp [W, repeatWhileNeq, Routine.machine, Routine.state, PointerMachine.step, heq]
  exact ⟨(1 : Fin (body.labels + 2)), rfl, (Trace.step st (Trace.refl _)).weaken le_rfl (by simp [Routine.state, Store.size])⟩

theorem whileNeq_step {R F : ℕ} {x y g : Fin R} {body : Routine R F} {s t u : Store R F}
    {kt pt ku pu : ℕ} (hne : s.reg x ≠ s.reg y)
    (first : body.Runs s t kt pt) (rest : (repeatWhileNeq x y g body).Runs t u ku pu) :
    (repeatWhileNeq x y g body).Runs s u (kt + 2 + ku) (max (max s.size pt) (max t.size pu)) := by
  let W := repeatWhileNeq x y g body
  obtain ⟨last, halt, walk⟩ := first
  obtain ⟨finish, stopped, suffix⟩ := rest
  let embed : Fin body.labels → Fin (body.labels + 2) := fun i => i.succ.succ
  have enter : W.machine.step (W.state W.first s) = some (W.state (embed body.first) s) := by
    simp [W, repeatWhileNeq, Routine.machine, Routine.state, PointerMachine.step, hne, embed]
  have mid := Routine.lift_trace body W embed
    (fun i h => by cases e : body.code i <;> simp_all [W, repeatWhileNeq, embed]) walk
  have back : W.machine.step (W.state (embed last) t) = some (W.state W.first t) := by
    simp [W, repeatWhileNeq, Routine.machine, Routine.state, embed, halt, PointerMachine.step]
  have out := (Trace.step enter mid).then_ (Trace.step back suffix)
  exact ⟨finish, stopped, out.weaken (by omega) (by rfl)⟩

/-! ### Section 2: Node-Oriented `(2,4)`-Tree Model (`NTree`, `NPath`, `Tree24Rep`) -/

/-- A stored item with its stable physical heap address, real search key, and opaque payload. -/
structure Item where
  addr : ℕ
  key : ℝ
  payload : Word
  deriving DecidableEq

/-- Bottom-height (`h = 0`) node of a node-oriented `(2,4)`-tree: stores `1..3` items. -/
structure LeafNode where
  addr : ℕ
  items : List Item
  hlo : 1 ≤ items.length
  hhi : items.length ≤ 3

/-- Internal (`h + 1`) node of a node-oriented `(2,4)`-tree: stores `1..3` items and
`items.length + 1` children (`2..4`). -/
structure BranchNode (T : Type) where
  addr : ℕ
  items : List Item
  children : List T
  hlo : 1 ≤ items.length
  hhi : items.length ≤ 3
  hlen : children.length = items.length + 1

/-- Perfectly balanced node-oriented `(2,4)`-tree of uniform height `h`. -/
def NTree : ℕ → Type
  | 0 => LeafNode
  | h + 1 => BranchNode (NTree h)

def NTree.rootAddr : {h : ℕ} → NTree h → ℕ
  | 0, t => t.addr
  | _ + 1, t => t.addr

def NTree.rootItems : {h : ℕ} → NTree h → List Item
  | 0, t => t.items
  | _ + 1, t => t.items

theorem NTree.rootItems_bounds : ∀ {h : ℕ} (t : NTree h),
    1 ≤ t.rootItems.length ∧ t.rootItems.length ≤ 3
  | 0, t => ⟨t.hlo, t.hhi⟩
  | _ + 1, t => ⟨t.hlo, t.hhi⟩

/-- Effective `(2,4)` degree of the root node (`#items + 1 ∈ {2, 3, 4}`). -/
def NTree.rootDegree {h : ℕ} (t : NTree h) : ℕ := t.rootItems.length + 1

theorem NTree.rootDegree_bounds {h : ℕ} (t : NTree h) :
    2 ≤ t.rootDegree ∧ t.rootDegree ≤ 4 := by
  have ⟨h1, h2⟩ := t.rootItems_bounds
  simp only [rootDegree]; omega

/-- Interleave `k + 1` child item-lists around `k` separator items. -/
def interleave {α : Type*} : List (List α) → List α → List α
  | [c], [] => c
  | c :: cs, x :: xs => c ++ [x] ++ interleave cs xs
  | _, _ => []

def interleavePrefix {α : Type*} : List (List α) → List α → List α
  | c :: cs, x :: xs => c ++ [x] ++ interleavePrefix cs xs
  | _, _ => []

def interleaveSuffix {α : Type*} : List α → List (List α) → List α
  | x :: xs, c :: cs => [x] ++ c ++ interleaveSuffix xs cs
  | _, _ => []

theorem interleave_length {α : Type*} : ∀ (cs : List (List α)) (xs : List α),
    cs.length = xs.length + 1 →
    (interleave cs xs).length = (cs.map List.length).sum + xs.length
  | [c], [], _ => by simp [interleave]
  | c :: c' :: cs, x :: xs, h => by
      have h' : (c' :: cs).length = xs.length + 1 := by simpa using h
      have ih := interleave_length (c' :: cs) xs h'
      simp only [interleave, List.length_append, List.length_cons, List.length_nil,
        List.map_cons, List.sum_cons] at ih ⊢
      omega
  | [], _, h => by simp at h
  | [_], _ :: _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h

theorem interleave_split {α : Type*} :
    ∀ (lCs : List (List α)) (lIts : List α) (f : List α) (rIts : List α) (rCs : List (List α)),
      lCs.length = lIts.length → rCs.length = rIts.length →
      interleave (lCs ++ [f] ++ rCs) (lIts ++ rIts) =
        interleavePrefix lCs lIts ++ f ++ interleaveSuffix rIts rCs
  | [], [], f, [], [], _, _ => by simp [interleave, interleavePrefix, interleaveSuffix]
  | [], [], f, r :: rs, c :: cs, _, hr => by
      have hr' : cs.length = rs.length := by simpa using hr
      have ih := interleave_split [] [] c rs cs rfl hr'
      simp only [List.nil_append, List.cons_append, interleavePrefix, interleaveSuffix] at ih ⊢
      cases rs with
      | nil =>
          cases cs with
          | nil => simp [interleave, interleaveSuffix]
          | cons _ _ => simp at hr'
      | cons r2 rs2 =>
          cases cs with
          | nil => simp at hr'
          | cons c2 cs2 =>
              simp only [interleave] at ih ⊢
              rw [ih]
              simp [interleaveSuffix, List.append_assoc]
  | c :: cs, x :: xs, f, rIts, rCs, hl, hr => by
      have hl' : cs.length = xs.length := by simpa using hl
      have ih := interleave_split cs xs f rIts rCs hl' hr
      change interleave (c :: (cs ++ [f] ++ rCs)) (x :: (xs ++ rIts)) = _
      simp only [interleave, interleavePrefix]
      rw [ih]
      simp [List.append_assoc]
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | [], [], _, [], _ :: _, _, hr => by simp at hr
  | [], [], _, _ :: _, [], _, hr => by simp at hr

theorem interleave_mem_iff {α : Type*} :
    ∀ (cs : List (List α)) (xs : List α), cs.length = xs.length + 1 →
      ∀ a, a ∈ interleave cs xs ↔ a ∈ xs ∨ ∃ c ∈ cs, a ∈ c
  | [c], [], _, a => by simp [interleave]
  | c :: c' :: cs, x :: xs, h, a => by
      have h' : (c' :: cs).length = xs.length + 1 := by simpa using h
      have ih := interleave_mem_iff (c' :: cs) xs h' a
      simp only [interleave, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      rw [ih]
      constructor
      · rintro ((hac | rfl) | hxs | ⟨d, hd, had⟩)
        · exact .inr ⟨c, .inl rfl, hac⟩
        · exact .inl (.inl rfl)
        · exact .inl (.inr hxs)
        · exact .inr ⟨d, .inr (List.mem_cons.mp hd), had⟩
      · rintro ((rfl | hxs) | ⟨d, rfl | hd, had⟩)
        · exact .inl (.inr rfl)
        · exact .inr (.inl hxs)
        · exact .inl (.inl had)
        · exact .inr (.inr ⟨d, List.mem_cons.mpr hd, had⟩)
  | [], _, h, _ => by simp at h
  | [_], _ :: _, h, _ => by simp at h
  | _ :: _ :: _, [], h, _ => by simp at h

/-- In-order sequence of all stored items in `t`. -/
def NTree.inOrder : {h : ℕ} → NTree h → List Item
  | 0, t => t.items
  | _ + 1, t => interleave (t.children.map NTree.inOrder) t.items

/-- Tree node addresses at height `d` (`d = 0` bottom, `d = h` root), left to right. -/
def NTree.levelAt : {h : ℕ} → ℕ → NTree h → List ℕ
  | 0, 0, t => [t.addr]
  | 0, _ + 1, _ => []
  | h + 1, d, t =>
      if d = h + 1 then [t.addr]
      else t.children.flatMap (NTree.levelAt d)

/-- Total number of tree-node records in `t`. -/
def NTree.nodeCount : {h : ℕ} → NTree h → ℕ
  | 0, _ => 1
  | _ + 1, t => 1 + (t.children.map NTree.nodeCount).sum

/-- Total `(2,4)` degree-credit potential of `t`. -/
def NTree.credit : {h : ℕ} → NTree h → ℕ
  | 0, t => degreeCredit (t.items.length + 1)
  | _ + 1, t => degreeCredit (t.items.length + 1) + (t.children.map NTree.credit).sum

/-- List of all tree-node levels `[level 0, ..., level h]`. -/
def NTree.nodeLevels {h : ℕ} (t : NTree h) : List (List ℕ) :=
  (List.range (h + 1)).map (fun d => t.levelAt d)

/-- All levels including level 0 = items, levels `1..h+1` = tree nodes. -/
def NTree.allLevels {h : ℕ} (t : NTree h) : List (List ℕ) :=
  t.inOrder.map Item.addr :: t.nodeLevels

def NTree.allItemAddrs {h : ℕ} (t : NTree h) : List ℕ :=
  t.inOrder.map Item.addr

def NTree.allNodeAddrs {h : ℕ} (t : NTree h) : List ℕ :=
  t.nodeLevels.flatten

def NTree.allAddrs {h : ℕ} (t : NTree h) : List ℕ :=
  t.allItemAddrs ++ t.allNodeAddrs

/-- Lookup the degree (`#items + 1`) of a tree node address inside `t` (0 if absent). -/
def NTree.degreeAt : {h : ℕ} → NTree h → ℕ → ℕ
  | 0, t, a => if a = t.addr then t.items.length + 1 else 0
  | _ + 1, t, a =>
      if a = t.addr then t.items.length + 1
      else (t.children.map (fun c => c.degreeAt a)).sum

theorem NTree.levelAt_self : ∀ {h : ℕ} (t : NTree h), t.levelAt h = [t.rootAddr]
  | 0, _ => rfl
  | _ + 1, _ => by simp [levelAt, rootAddr]

theorem NTree.levelAt_gt : ∀ {h d : ℕ} (t : NTree h), h < d → t.levelAt d = []
  | 0, d, _, hd => by cases d with | zero => omega | succ _ => rfl
  | h + 1, d, t, hd => by
      have hne : d ≠ h + 1 := by omega
      simp only [levelAt, hne, ↓reduceIte, List.flatMap_eq_nil_iff]
      intro c _
      exact levelAt_gt c (by omega)

theorem NTree.levelAt_nonempty : ∀ {h d : ℕ} (t : NTree h), d ≤ h → t.levelAt d ≠ []
  | 0, 0, _, _ => by simp [levelAt]
  | 0, d + 1, _, hd => by omega
  | h + 1, d, t, hd => by
      by_cases eq : d = h + 1
      · simp [levelAt, eq]
      · simp only [levelAt, eq, ↓reduceIte, ne_eq, List.flatMap_eq_nil_iff, not_forall]
        have hpos : 0 < t.children.length := by have := t.hlo; have := t.hlen; omega
        refine ⟨t.children[0], List.getElem_mem hpos, levelAt_nonempty t.children[0] (by omega)⟩

theorem NTree.inOrder_length_ge : ∀ {h : ℕ} (t : NTree h), 2 ^ (h + 1) - 1 ≤ t.inOrder.length
  | 0, t => by simpa [inOrder] using t.hlo
  | h + 1, t => by
      have hlen := interleave_length (t.children.map NTree.inOrder) t.items (by simp [t.hlen])
      have hcs : ∀ c ∈ t.children, 2 ^ (h + 1) - 1 ≤ c.inOrder.length :=
        fun c _ => inOrder_length_ge c
      have hsum : t.children.length * (2 ^ (h + 1) - 1) ≤
          ((t.children.map NTree.inOrder).map List.length).sum := by
        suffices ∀ (cs : List (NTree h)),
            cs.length * (2 ^ (h + 1) - 1) ≤ ((cs.map NTree.inOrder).map List.length).sum from
          this t.children
        intro cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
            simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
            have hc := inOrder_length_ge c
            omega
      have hc2 : 2 ≤ t.children.length := by have := t.hlo; have := t.hlen; omega
      have h1 : 1 ≤ t.items.length := t.hlo
      have hpow : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
      have hmul : 2 * (2 ^ (h + 1) - 1) ≤ t.children.length * (2 ^ (h + 1) - 1) :=
        Nat.mul_le_mul_right _ hc2
      have hpow2 : 2 ^ (h + 1 + 1) = 2 * 2 ^ (h + 1) := by ring
      change 2 ^ (h + 1 + 1) - 1 ≤ (interleave (t.children.map NTree.inOrder) t.items).length
      rw [hlen]
      omega

theorem NTree.inOrder_nonempty {h : ℕ} (t : NTree h) : t.inOrder ≠ [] := by
  intro hem
  have hge := t.inOrder_length_ge
  have hpow : 2 ≤ 2 ^ (h + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hem] at hge
  simp at hge
  omega

theorem NTree.nodeCount_le_inOrder : ∀ {h : ℕ} (t : NTree h), t.nodeCount ≤ t.inOrder.length
  | 0, t => by simpa [nodeCount, inOrder] using t.hlo
  | h + 1, t => by
      have hlen := interleave_length (t.children.map NTree.inOrder) t.items (by simp [t.hlen])
      have hsum : (t.children.map NTree.nodeCount).sum ≤
          ((t.children.map NTree.inOrder).map List.length).sum := by
        suffices ∀ (cs : List (NTree h)),
            (cs.map NTree.nodeCount).sum ≤ ((cs.map NTree.inOrder).map List.length).sum from
          this t.children
        intro cs
        induction cs with
        | nil => simp
        | cons c cs ih =>
            simp only [List.map_cons, List.sum_cons]
            have hc := nodeCount_le_inOrder c
            omega
      have h1 : 1 ≤ t.items.length := t.hlo
      change 1 + (t.children.map NTree.nodeCount).sum ≤
        (interleave (t.children.map NTree.inOrder) t.items).length
      rw [hlen]
      omega

private theorem sum_range_flatMap {α : Type*} (n : ℕ) (cs : List α) (f : ℕ → α → List ℕ) :
    ((List.range n).map (fun d => cs.flatMap (f d))).flatten.length =
      (cs.map (fun c => ((List.range n).map (fun d => f d c)).flatten.length)).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, ih]
      have hflat : (cs.flatMap (f n)).length = (cs.map (fun c => (f n c).length)).sum := by
        induction cs with
        | nil => simp
        | cons c cs _ => simp [List.flatMap_cons]
      rw [hflat]
      clear ih hflat
      induction cs with
      | nil => simp
      | cons c cs ihc =>
          simp only [List.map_cons, List.sum_cons]
          omega

theorem NTree.allNodeAddrs_length : ∀ {h : ℕ} (t : NTree h), t.allNodeAddrs.length = t.nodeCount
  | 0, t => by simp [allNodeAddrs, nodeLevels, levelAt, nodeCount]
  | h + 1, t => by
      have hlast : t.levelAt (h + 1) = [t.addr] := by simp [levelAt]
      have hpre : (List.range (h + 1)).map (fun d => t.levelAt d) =
          (List.range (h + 1)).map (fun d => t.children.flatMap (NTree.levelAt d)) := by
        apply List.map_congr_left
        intro d hd
        have hlt : d < h + 1 := List.mem_range.mp hd
        have hne : d ≠ h + 1 := by omega
        simp [levelAt, hne]
      change ((List.range (h + 2)).map (fun d => t.levelAt d)).flatten.length =
        1 + (t.children.map NTree.nodeCount).sum
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, hlast, hpre, sum_range_flatMap]
      have hch : t.children.map (fun c => ((List.range (h + 1)).map (fun d => c.levelAt d)).flatten.length) =
          t.children.map NTree.nodeCount := by
        apply List.map_congr_left
        intro c _
        exact allNodeAddrs_length c
      rw [hch]
      simp [Nat.add_comm]

theorem NTree.allAddrs_length_le {h : ℕ} (t : NTree h) :
    t.allAddrs.length ≤ 2 * t.inOrder.length := by
  simp only [allAddrs, allItemAddrs, List.length_append, List.length_map, allNodeAddrs_length]
  have := t.nodeCount_le_inOrder
  omega

theorem NTree.mem_allNodeAddrs_iff {h : ℕ} (t : NTree h) (a : ℕ) :
    a ∈ t.allNodeAddrs ↔ ∃ d ≤ h, a ∈ t.levelAt d := by
  simp only [allNodeAddrs, nodeLevels, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨L, ⟨d, hd, rfl⟩, ha⟩
    exact ⟨d, by omega, ha⟩
  · rintro ⟨d, hd, ha⟩
    exact ⟨t.levelAt d, ⟨d, by omega, rfl⟩, ha⟩

theorem NTree.mem_allNodeAddrs_branch {h : ℕ} (t : NTree (h + 1)) (a : ℕ) :
    a ∈ t.allNodeAddrs ↔ a = t.addr ∨ ∃ c ∈ t.children, a ∈ c.allNodeAddrs := by
  rw [mem_allNodeAddrs_iff]
  constructor
  · rintro ⟨d, hd, ha⟩
    by_cases eq : d = h + 1
    · subst eq
      simp only [levelAt, ↓reduceIte, List.mem_singleton] at ha
      exact .inl ha
    · simp only [levelAt, eq, ↓reduceIte, List.mem_flatMap] at ha
      obtain ⟨c, hc, hac⟩ := ha
      exact .inr ⟨c, hc, (mem_allNodeAddrs_iff c a).mpr ⟨d, by omega, hac⟩⟩
  · rintro (rfl | ⟨c, hc, hac⟩)
    · exact ⟨h + 1, le_rfl, by simp [levelAt]⟩
    · obtain ⟨d, hd, had⟩ := (mem_allNodeAddrs_iff c a).mp hac
      have hne : d ≠ h + 1 := by omega
      exact ⟨d, by omega, by simp only [levelAt, hne, ↓reduceIte, List.mem_flatMap]; exact ⟨c, hc, had⟩⟩

theorem NTree.degreeAt_eq_zero_of_not_mem : ∀ {h : ℕ} (t : NTree h) {a : ℕ},
    a ∉ t.allNodeAddrs → t.degreeAt a = 0
  | 0, t, a, hna => by
      have hne : a ≠ t.addr := fun eq => hna (by simp [allNodeAddrs, nodeLevels, levelAt, eq])
      simp [degreeAt, hne]
  | h + 1, t, a, hna => by
      have hne : a ≠ t.addr := fun eq => hna ((mem_allNodeAddrs_branch t a).mpr (.inl eq))
      simp only [degreeAt, hne, ↓reduceIte, List.sum_eq_zero_iff, List.mem_map]
      rintro _ ⟨c, hc, rfl⟩
      exact degreeAt_eq_zero_of_not_mem c (fun hm => hna ((mem_allNodeAddrs_branch t a).mpr (.inr ⟨c, hc, hm⟩)))

private theorem nodup_branch_children {h : ℕ} (t : NTree (h + 1)) (hnd : t.allNodeAddrs.Nodup) :
    t.addr ∉ (t.children.flatMap NTree.allNodeAddrs) ∧
    (∀ c ∈ t.children, c.allNodeAddrs.Nodup) ∧
    t.children.Pairwise (fun c1 c2 => ∀ x, x ∈ c1.allNodeAddrs → x ∉ c2.allNodeAddrs) := by
  have hpre : t.allNodeAddrs =
      ((List.range (h + 1)).map (fun d => t.children.flatMap (NTree.levelAt d))).flatten ++ [t.addr] := by
    change ((List.range (h + 2)).map (fun d => t.levelAt d)).flatten = _
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
      List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    have h1 : t.levelAt (h + 1) = [t.addr] := by simp [NTree.levelAt]
    rw [h1]
    congr 1
    congr 1
    apply List.map_congr_left
    intro d hd
    have hlt : d < h + 1 := List.mem_range.mp hd
    simp [NTree.levelAt, Nat.ne_of_lt hlt]
  rw [hpre] at hnd
  have hndSplit := List.nodup_append.mp hnd
  have hndLow : ((List.range (h + 1)).map (fun d => t.children.flatMap (NTree.levelAt d))).flatten.Nodup :=
    hndSplit.1
  have hnotAddr : ∀ x ∈ ((List.range (h + 1)).map (fun d => t.children.flatMap (NTree.levelAt d))).flatten,
      x ≠ t.addr := by
    intro x hx eq
    exact hndSplit.2.2 x hx t.addr List.mem_cons_self eq
  have hndEach : ∀ d < h + 1, (t.children.flatMap (NTree.levelAt d)).Nodup := by
    intro d hd
    have hperm := List.nodup_flatten.mp hndLow
    exact hperm.1 _ (List.mem_map.mpr ⟨d, List.mem_range.mpr hd, rfl⟩)
  have hdisjLevel : ∀ d1 < h + 1, ∀ d2 < h + 1, d1 ≠ d2 →
      ∀ x ∈ t.children.flatMap (NTree.levelAt d1), x ∉ t.children.flatMap (NTree.levelAt d2) := by
    intro d1 hd1 d2 hd2 hne x hx1 hx2
    have hpw := (List.nodup_flatten.mp hndLow).2
    rw [List.pairwise_map] at hpw
    have hr := List.pairwise_iff_getElem.mp hpw
    by_cases hlt : d1 < d2
    · have hget := hr d1 d2 (by simpa using hd1) (by simpa using hd2) hlt
      simp only [List.getElem_range] at hget
      exact hget hx1 hx2
    · have hgt : d2 < d1 := by omega
      have hget := hr d2 d1 (by simpa using hd2) (by simpa using hd1) hgt
      simp only [List.getElem_range] at hget
      exact hget hx2 hx1
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    obtain ⟨c, hc, hac⟩ := List.mem_flatMap.mp hm
    obtain ⟨d, hd, had⟩ := (NTree.mem_allNodeAddrs_iff c t.addr).mp hac
    apply hnotAddr t.addr _ rfl
    exact List.mem_flatten.mpr ⟨t.children.flatMap (NTree.levelAt d),
      List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩,
      List.mem_flatMap.mpr ⟨c, hc, had⟩⟩
  · intro c hc
    change ((List.range (h + 1)).map (fun d => c.levelAt d)).flatten.Nodup
    rw [List.nodup_flatten]
    constructor
    · intro L hL
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hL
      have hndD := hndEach d (List.mem_range.mp hd)
      exact (List.nodup_flatMap.mp hndD).1 c hc
    · rw [List.pairwise_map]
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_range]
      intro x hxi hxj
      exact hdisjLevel i (by simpa using hi) j (by simpa using hj) (by omega) x
        (List.mem_flatMap.mpr ⟨c, hc, hxi⟩) (List.mem_flatMap.mpr ⟨c, hc, hxj⟩)
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hxi hxj
    obtain ⟨d1, hd1, hx1⟩ := (NTree.mem_allNodeAddrs_iff t.children[i] x).mp hxi
    obtain ⟨d2, hd2, hx2⟩ := (NTree.mem_allNodeAddrs_iff t.children[j] x).mp hxj
    by_cases heq : d1 = d2
    · subst heq
      have hpw := (List.nodup_flatMap.mp (hndEach d1 (by omega))).2
      have hget := (List.pairwise_iff_getElem.mp hpw) i j hi hj hij
      exact hget hx1 hx2
    · exact hdisjLevel d1 (by omega) d2 (by omega) heq x
        (List.mem_flatMap.mpr ⟨t.children[i], List.getElem_mem hi, hx1⟩)
        (List.mem_flatMap.mpr ⟨t.children[j], List.getElem_mem hj, hx2⟩)

theorem NTree.degreeAt_bounds : ∀ {h : ℕ} (t : NTree h), t.allNodeAddrs.Nodup →
    ∀ a ∈ t.allNodeAddrs, 2 ≤ t.degreeAt a ∧ t.degreeAt a ≤ 4
  | 0, t, _, a, ha => by
      have hEq : a = t.addr := by simpa [allNodeAddrs, nodeLevels, levelAt] using ha
      subst hEq
      have h1 := t.hlo; have h2 := t.hhi
      simp only [degreeAt, ↓reduceIte]; exact ⟨by omega, by omega⟩
  | h + 1, t, hnd, a, ha => by
      obtain ⟨hnotAddr, hndCh, hdisjCh⟩ := nodup_branch_children t hnd
      rcases (mem_allNodeAddrs_branch t a).mp ha with rfl | ⟨c, hc, hac⟩
      · have h1 := t.hlo; have h2 := t.hhi
        simp only [degreeAt, ↓reduceIte]; exact ⟨by omega, by omega⟩
      · have hne : a ≠ t.addr := fun eq => hnotAddr (List.mem_flatMap.mpr ⟨c, hc, eq ▸ hac⟩)
        simp only [degreeAt, hne, ↓reduceIte]
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
        have hsum : (t.children.map (fun x => x.degreeAt a)).sum = t.children[idx].degreeAt a := by
          have hpw := List.pairwise_iff_getElem.mp hdisjCh
          have hzeros : ∀ j (hj : j < t.children.length), j ≠ idx → t.children[j].degreeAt a = 0 := by
            intro j hj hneIdx
            apply degreeAt_eq_zero_of_not_mem
            by_cases hlt : j < idx
            · intro hmem
              exact hpw j idx hj hidx hlt a hmem hac
            · intro hmem
              exact hpw idx j hidx hj (by omega) a hac hmem
          clear hpw hdisjCh hndCh hnotAddr hnd ha hne
          suffices ∀ (k : ℕ) (xs : List (NTree h)) (hk : k < xs.length),
              (∀ j (hj : j < xs.length), j ≠ k → xs[j].degreeAt a = 0) →
              (xs.map (fun x => x.degreeAt a)).sum = xs[k].degreeAt a from
            this idx t.children hidx hzeros
          intro k xs
          induction xs generalizing k with
          | nil => intro hk; simp at hk
          | cons y ys ih =>
              intro hk hz
              cases k with
              | zero =>
                  have hyz : (ys.map (fun x => x.degreeAt a)).sum = 0 := by
                    rw [List.sum_eq_zero_iff]
                    intro v hv
                    obtain ⟨z, hzMem, rfl⟩ := List.mem_map.mp hv
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzMem
                    exact hz (j + 1) (by simpa using hj) (by omega)
                  simp [hyz]
              | succ k =>
                  have hy0 : y.degreeAt a = 0 := hz 0 (by simp) (by omega)
                  have hrest := ih k (by simpa using hk) (fun j hj hne => hz (j + 1) (by simpa using hj) (by omega))
                  simp [hy0, hrest]
        rw [hsum]
        exact degreeAt_bounds t.children[idx] (hndCh _ (List.getElem_mem hidx)) a hac

theorem NTree.potential_eq_credit : ∀ {h : ℕ} (t : NTree h), t.allNodeAddrs.Nodup →
    (t.allNodeAddrs.map (fun a => degreeCredit (t.degreeAt a))).sum = t.credit
  | 0, t, _ => by
      simp [allNodeAddrs, nodeLevels, levelAt, degreeAt, credit]
  | h + 1, t, hnd => by
      obtain ⟨hnotAddr, hndCh, hdisjCh⟩ := nodup_branch_children t hnd
      have hperm : t.allNodeAddrs.Perm (t.addr :: t.children.flatMap NTree.allNodeAddrs) := by
        have hpre : t.allNodeAddrs =
            ((List.range (h + 1)).map (fun d => t.children.flatMap (NTree.levelAt d))).flatten ++ [t.addr] := by
          change ((List.range (h + 2)).map (fun d => t.levelAt d)).flatten = _
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
            List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          have h1 : t.levelAt (h + 1) = [t.addr] := by simp [levelAt]
          rw [h1]
          congr 1; congr 1
          apply List.map_congr_left
          intro d hd
          simp [levelAt, Nat.ne_of_lt (List.mem_range.mp hd)]
        rw [hpre]
        refine (List.perm_append_singleton t.addr _).trans ?_
        apply List.Perm.cons
        suffices ∀ (n : ℕ) (cs : List (NTree h)),
            ((List.range n).map (fun d => cs.flatMap (NTree.levelAt d))).flatten.Perm
              (cs.flatMap (fun c => ((List.range n).map (fun d => c.levelAt d)).flatten)) from
          this (h + 1) t.children
        intro n cs
        induction n with
        | zero => simp
        | succ n ih =>
            simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
              List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
            refine (ih.append_right _).trans ?_
            clear ih
            induction cs with
            | nil => simp
            | cons c cs ihc =>
                simp only [List.flatMap_cons]
                have hmid :
                    (((List.range n).map (fun d => c.levelAt d)).flatten ++
                        cs.flatMap (fun c => ((List.range n).map (fun d => c.levelAt d)).flatten)) ++
                      (c.levelAt n ++ cs.flatMap (NTree.levelAt n)) |>.Perm
                    ((((List.range n).map (fun d => c.levelAt d)).flatten ++ c.levelAt n) ++
                      (cs.flatMap (fun c => ((List.range n).map (fun d => c.levelAt d)).flatten) ++
                        cs.flatMap (NTree.levelAt n))) := by
                  simp only [List.append_assoc]
                  apply List.Perm.append_left
                  rw [← List.append_assoc, ← List.append_assoc]
                  exact List.perm_append_comm.append_right _
                exact hmid.trans (List.Perm.append_left _ ihc)
      rw [(hperm.map _).sum_eq]
      simp only [List.map_cons, List.sum_cons, degreeAt, ↓reduceIte, credit]
      congr 1
      rw [List.map_flatMap]
      have hsumFlat : ∀ (xs : List (NTree h)) (f : NTree h → List ℕ),
          (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
        intro xs f; induction xs with | nil => simp | cons a as ih => simp [List.flatMap_cons, ih]
      rw [hsumFlat]
      have hchEq : ∀ (i : ℕ) (hi : i < t.children.length),
          ((t.children[i].allNodeAddrs.map (fun a => degreeCredit (t.degreeAt a))).sum) =
            t.children[i].credit := by
        intro i hi
        have hmapEq : t.children[i].allNodeAddrs.map (fun a => degreeCredit (t.degreeAt a)) =
            t.children[i].allNodeAddrs.map (fun a => degreeCredit (t.children[i].degreeAt a)) := by
          apply List.map_congr_left
          intro a ha
          congr 1
          have hne : a ≠ t.addr := fun eq => hnotAddr (List.mem_flatMap.mpr ⟨t.children[i], List.getElem_mem hi, eq ▸ ha⟩)
          simp only [degreeAt, hne, ↓reduceIte]
          have hpw := List.pairwise_iff_getElem.mp hdisjCh
          have hzeros : ∀ j (hj : j < t.children.length), j ≠ i → t.children[j].degreeAt a = 0 := by
            intro j hj hneIdx
            apply degreeAt_eq_zero_of_not_mem
            by_cases hlt : j < i
            · exact fun hmem => hpw j i hj hi hlt a hmem ha
            · exact fun hmem => hpw i j hi hj (by omega) a ha hmem
          clear hpw hne
          suffices ∀ (k : ℕ) (xs : List (NTree h)) (hk : k < xs.length),
              (∀ j (hj : j < xs.length), j ≠ k → xs[j].degreeAt a = 0) →
              (xs.map (fun x => x.degreeAt a)).sum = xs[k].degreeAt a from
            this i t.children hi hzeros
          intro k xs
          induction xs generalizing k with
          | nil => intro hk; simp at hk
          | cons y ys ih =>
              intro hk hz
              cases k with
              | zero =>
                  have hyz : (ys.map (fun x => x.degreeAt a)).sum = 0 := by
                    rw [List.sum_eq_zero_iff]
                    intro v hv
                    obtain ⟨z, hzMem, rfl⟩ := List.mem_map.mp hv
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hzMem
                    exact hz (j + 1) (by simpa using hj) (by omega)
                  simp [hyz]
              | succ k =>
                  have hy0 : y.degreeAt a = 0 := hz 0 (by simp) (by omega)
                  have hrest := ih k (by simpa using hk) (fun j hj hne => hz (j + 1) (by simpa using hj) (by omega))
                  simp [hy0, hrest]
        rw [hmapEq]
        exact potential_eq_credit t.children[i] (hndCh _ (List.getElem_mem hi))
      have hlistEq : List.map (fun x => (List.map (fun a => degreeCredit (t.degreeAt a)) x.allNodeAddrs).sum) t.children =
          t.children.map NTree.credit := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp only [List.getElem_map]
          exact hchEq i (by simpa using h1)
      exact congrArg List.sum hlistEq

/-! #### Physical Heap Invariants (`DLLAt`, `ItemStored`, `NodesStored`, `Tree24Model`, `Tree24Rep`) -/

def optPtr : Option ℕ → Word
  | none => .nil
  | some a => .ptr a

@[simp] theorem ptrAt_optPtr (o : Option ℕ) :
    ptrAt (fun _ => optPtr o) prevField = o := by
  cases o <;> rfl

theorem ptrAt_eq_of_eq {row : Record} {f : Fields} {o : Option ℕ}
    (h : row f = optPtr o) : ptrAt row f = o := by
  simp only [ptrAt, h]
  cases o <;> rfl

/-- Doubly-linked level invariant with self-loop at index `0` (`xs[0 - 1]? = xs[0]?`)
and `.nil` at the right end, matching `FingerTree24.levelLinks` and `Arena.SpineAt nextField`. -/
def DLLAt (owned : Rows) (xs : List ℕ) : Prop :=
  ∀ i (hi : i < xs.length),
    ∃ row, owned.lookup xs[i] = some row ∧
      row prevField = optPtr xs[i - 1]? ∧
      row nextField = optPtr xs[i + 1]?

theorem DLLAt.toLevelLinks {owned : Rows} {xs : List ℕ} (h : DLLAt owned xs) :
    levelLinks owned xs := by
  intro i a hi
  have hlt : i < xs.length := by
    by_contra! hge
    simp [List.getElem?_eq_none hge] at hi
  have ha : xs[i] = a := by simpa [List.getElem?_eq_getElem hlt] using hi
  obtain ⟨row, hlk, hprv, hnxt⟩ := h i hlt
  rw [ha] at hlk
  exact ⟨row, hlk, ptrAt_eq_of_eq hprv, ptrAt_eq_of_eq hnxt⟩

private theorem spineAt_of_next {owned : Rows} : ∀ (xs : List ℕ),
    (∀ i (hi : i < xs.length),
      ∃ row, owned.lookup xs[i] = some row ∧ row nextField = optPtr xs[i + 1]?) →
    Arena.SpineAt nextField owned xs
  | [], _ => trivial
  | a :: xs, h => by
      obtain ⟨row, hlk, hnxt⟩ := h 0 (by simp)
      refine ⟨⟨row, by simpa using hlk, ?_⟩, ?_⟩
      · cases xs <;> simpa [optPtr, Arena.front] using hnxt
      · apply spineAt_of_next xs
        intro i hi
        obtain ⟨r, hl, hn⟩ := h (i + 1) (by simpa using hi)
        exact ⟨r, by simpa using hl, by simpa using hn⟩

theorem DLLAt.toSpineAt {owned : Rows} {xs : List ℕ} (h : DLLAt owned xs) :
    Arena.SpineAt nextField owned xs :=
  spineAt_of_next xs (fun i hi => by
    obtain ⟨row, hlk, _, hnxt⟩ := h i hi
    exact ⟨row, hlk, hnxt⟩)

theorem DLLAt.congr {h1 h2 : Rows} {xs : List ℕ} (hd : DLLAt h1 xs)
    (heq : ∀ a ∈ xs, ∀ r1, h1.lookup a = some r1 →
      ∃ r2, h2.lookup a = some r2 ∧ r2 prevField = r1 prevField ∧ r2 nextField = r1 nextField) :
    DLLAt h2 xs := by
  intro i hi
  obtain ⟨r1, hl1, hp, hn⟩ := hd i hi
  obtain ⟨r2, hl2, hp2, hn2⟩ := heq xs[i] (List.getElem_mem hi) r1 hl1
  exact ⟨r2, hl2, hp2.trans hp, hn2.trans hn⟩

/-- General DLL splice-after: inserting `y` right after `x` in `pre ++ [x] ++ suf`. -/
theorem DLLAt.insertAfter {h1 h2 : Rows} {pre suf : List ℕ} {x y : ℕ}
    (hd : DLLAt h1 (pre ++ [x] ++ suf))
    (hx : ∃ r, h2.lookup x = some r ∧
      r prevField = optPtr (if pre = [] then some x else pre.getLast?) ∧
      r nextField = .ptr y)
    (hy : ∃ r, h2.lookup y = some r ∧
      r prevField = .ptr x ∧ r nextField = optPtr suf.head?)
    (hsuf0 : ∀ s ss, suf = s :: ss →
      ∃ r, h2.lookup s = some r ∧
        r prevField = .ptr y ∧ r nextField = optPtr ss.head?)
    (hpre : ∀ a ∈ pre, ∀ r1, h1.lookup a = some r1 →
      ∃ r2, h2.lookup a = some r2 ∧ r2 prevField = r1 prevField ∧ r2 nextField = r1 nextField)
    (hsufTail : ∀ a ∈ suf.drop 1, ∀ r1, h1.lookup a = some r1 →
      ∃ r2, h2.lookup a = some r2 ∧ r2 prevField = r1 prevField ∧ r2 nextField = r1 nextField) :
    DLLAt h2 (pre ++ [x, y] ++ suf) := by
  intro i hi
  have hlen : i < pre.length + 2 + suf.length := by simp at hi; omega
  by_cases hlt : i < pre.length
  · have hi1 : i < (pre ++ [x] ++ suf).length := by simp; omega
    obtain ⟨r1, hl1, hp1, hn1⟩ := hd i hi1
    have hget1 : (pre ++ [x] ++ suf)[i]'hi1 = pre[i]'hlt := by
      simp [List.getElem_append_left, hlt]
    have hget2 : (pre ++ [x, y] ++ suf)[i]'hi = pre[i]'hlt := by
      simp [List.getElem_append_left, hlt]
    rw [hget1] at hl1
    obtain ⟨r2, hl2, hp2, hn2⟩ := hpre pre[i] (List.getElem_mem hlt) r1 hl1
    refine ⟨r2, by rw [hget2]; exact hl2, ?_, ?_⟩
    · have hpEq : (pre ++ [x, y] ++ suf)[i - 1]? = (pre ++ [x] ++ suf)[i - 1]? := by
        rw [List.append_assoc, List.append_assoc,
          List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      rw [hpEq]; exact hp2.trans hp1
    · have hnEq : (pre ++ [x, y] ++ suf)[i + 1]? = (pre ++ [x] ++ suf)[i + 1]? := by
        by_cases hlt' : i + 1 < pre.length
        · rw [List.append_assoc, List.append_assoc,
            List.getElem?_append_left hlt', List.getElem?_append_left hlt']
        · have heq : i + 1 = pre.length := by omega
          rw [List.append_assoc, List.append_assoc, heq,
            List.getElem?_append_right le_rfl, List.getElem?_append_right le_rfl]
          simp
      rw [hnEq]; exact hn2.trans hn1
  · by_cases hxIdx : i = pre.length
    · subst hxIdx
      have hget : (pre ++ [x, y] ++ suf)[pre.length]'hi = x := by
        have h1 : (pre ++ [x, y] ++ suf)[pre.length]? = some x := by
          rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
        exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h1)
      obtain ⟨r, hl, hp, hn⟩ := hx
      refine ⟨r, by rw [hget]; exact hl, ?_, ?_⟩
      · cases hpreEq : pre with
        | nil =>
            simp [hpreEq] at hp ⊢
            exact hp
        | cons p ps =>
            have hlast : (p :: ps ++ [x, y] ++ suf)[(p :: ps).length - 1]? = (p :: ps).getLast? := by
              rw [List.append_assoc, List.getElem?_append_left (by simp)]
              simp [List.getLast?_eq_getElem?]
            rw [hlast]
            simpa [hpreEq] using hp
      · have hnxt : (pre ++ [x, y] ++ suf)[pre.length + 1]? = some y := by
          rw [List.append_assoc, List.getElem?_append_right (by omega)]
          have : pre.length + 1 - pre.length = 1 := by omega
          simp [this]
        rw [hnxt]; exact hn
    · by_cases hyIdx : i = pre.length + 1
      · subst hyIdx
        have hget : (pre ++ [x, y] ++ suf)[pre.length + 1]'hi = y := by
          have h1 : (pre ++ [x, y] ++ suf)[pre.length + 1]? = some y := by
            rw [List.append_assoc, List.getElem?_append_right (by omega)]
            have : pre.length + 1 - pre.length = 1 := by omega
            simp [this]
          exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h1)
        obtain ⟨r, hl, hp, hn⟩ := hy
        refine ⟨r, by rw [hget]; exact hl, ?_, ?_⟩
        · have hprv : (pre ++ [x, y] ++ suf)[pre.length + 1 - 1]? = some x := by
            rw [Nat.add_sub_cancel, List.append_assoc, List.getElem?_append_right le_rfl]; simp
          rw [hprv]; exact hp
        · have hnxt : (pre ++ [x, y] ++ suf)[pre.length + 1 + 1]? = suf.head? := by
            rw [List.getElem?_append_right (by simp)]
            have : pre.length + 1 + 1 - (pre ++ [x, y]).length = 0 := by simp
            rw [this, List.head?_eq_getElem?]
          rw [hnxt]; exact hn
      · by_cases hs0 : i = pre.length + 2
        · subst hs0
          have hsufNe : suf ≠ [] := by intro h; simp [h] at hlen
          cases suf with
          | nil => exact (hsufNe rfl).elim
          | cons s ss =>
              have hget : (pre ++ [x, y] ++ s :: ss)[pre.length + 2]'hi = s := by
                have h1 : (pre ++ [x, y] ++ s :: ss)[pre.length + 2]? = some s := by
                  rw [List.getElem?_append_right (by simp)]
                  simp
                exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h1)
              obtain ⟨r, hl, hp, hn⟩ := hsuf0 s ss rfl
              refine ⟨r, by rw [hget]; exact hl, ?_, ?_⟩
              · have hprv : (pre ++ [x, y] ++ s :: ss)[pre.length + 2 - 1]? = some y := by
                  rw [show pre.length + 2 - 1 = pre.length + 1 by omega,
                    List.append_assoc, List.getElem?_append_right (by omega)]
                  have : pre.length + 1 - pre.length = 1 := by omega
                  simp [this]
                rw [hprv]; exact hp
              · have hnxt : (pre ++ [x, y] ++ s :: ss)[pre.length + 2 + 1]? = ss.head? := by
                  rw [List.getElem?_append_right (by simp)]
                  have : pre.length + 2 + 1 - (pre ++ [x, y]).length = 1 := by simp
                  rw [this]
                  simp [List.head?_eq_getElem?]
                rw [hnxt]; exact hn
        · let j := i - (pre.length + 2)
          have hjPos : 1 ≤ j := by omega
          have hjLt : j < suf.length := by omega
          have hi1 : pre.length + 1 + j < (pre ++ [x] ++ suf).length := by simp; omega
          obtain ⟨r1, hl1, hp1, hn1⟩ := hd (pre.length + 1 + j) hi1
          have hget1 : (pre ++ [x] ++ suf)[pre.length + 1 + j]'hi1 = suf[j]'hjLt := by
            have h1 : (pre ++ [x] ++ suf)[pre.length + 1 + j]? = suf[j]? := by
              rw [List.getElem?_append_right (by simp)]
              simp
            rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hjLt] at h1
            exact Option.some.inj h1
          have hget2 : (pre ++ [x, y] ++ suf)[i]'hi = suf[j]'hjLt := by
            have h1 : (pre ++ [x, y] ++ suf)[i]? = suf[j]? := by
              rw [List.getElem?_append_right (by simp; omega)]
              congr 1; simp; omega
            rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hjLt] at h1
            exact Option.some.inj h1
          have hmemDrop : suf[j]'hjLt ∈ suf.drop 1 := by
            have : suf[j]'hjLt = (suf.drop 1)[j - 1]'(by simp; omega) := by
              simp; congr 1; omega
            rw [this]; exact List.getElem_mem _
          rw [hget1] at hl1
          obtain ⟨r2, hl2, hp2, hn2⟩ := hsufTail (suf[j]'hjLt) hmemDrop r1 hl1
          refine ⟨r2, by rw [hget2]; exact hl2, ?_, ?_⟩
          · have hpEq : (pre ++ [x, y] ++ suf)[i - 1]? = (pre ++ [x] ++ suf)[pre.length + 1 + j - 1]? := by
              rw [List.getElem?_append_right (by simp; omega),
                List.getElem?_append_right (by simp; omega)]
              congr 1; simp; omega
            rw [hpEq]; exact hp2.trans hp1
          · have hnEq : (pre ++ [x, y] ++ suf)[i + 1]? = (pre ++ [x] ++ suf)[pre.length + 1 + j + 1]? := by
              rw [List.getElem?_append_right (by simp; omega),
                List.getElem?_append_right (by simp; omega)]
              congr 1; simp; omega
            rw [hnEq]; exact hn2.trans hn1

/-- General DLL splice-before: inserting `y` right before `x` in `pre ++ [x] ++ suf`. -/
theorem DLLAt.insertBefore {h1 h2 : Rows} {pre suf : List ℕ} {x y : ℕ}
    (hd : DLLAt h1 (pre ++ [x] ++ suf))
    (hpreLast : ∀ p ps, pre = ps ++ [p] →
      ∃ r, h2.lookup p = some r ∧
        r prevField = optPtr (if ps = [] then some p else ps.getLast?) ∧
        r nextField = .ptr y)
    (hy : ∃ r, h2.lookup y = some r ∧
      r prevField = optPtr (if pre = [] then some y else pre.getLast?) ∧
      r nextField = .ptr x)
    (hx : ∃ r, h2.lookup x = some r ∧
      r prevField = .ptr y ∧ r nextField = optPtr suf.head?)
    (hpreInit : ∀ a ∈ pre.dropLast, ∀ r1, h1.lookup a = some r1 →
      ∃ r2, h2.lookup a = some r2 ∧ r2 prevField = r1 prevField ∧ r2 nextField = r1 nextField)
    (hsuf : ∀ a ∈ suf, ∀ r1, h1.lookup a = some r1 →
      ∃ r2, h2.lookup a = some r2 ∧ r2 prevField = r1 prevField ∧ r2 nextField = r1 nextField) :
    DLLAt h2 (pre ++ [y, x] ++ suf) := by
  intro i hi
  have hlen : i < pre.length + 2 + suf.length := by simp at hi; omega
  by_cases hlt : i < pre.length
  · by_cases hlast : i + 1 = pre.length
    · have hne : pre ≠ [] := by intro h; simp [h] at hlt
      let ps := pre.dropLast
      let p := pre.getLast hne
      have hpreEq : pre = ps ++ [p] := (List.dropLast_append_getLast hne).symm
      have hiEq : i = ps.length := by
        have : pre.length = ps.length + 1 := by rw [hpreEq]; simp
        omega
      have hget : (pre ++ [y, x] ++ suf)[i]'hi = p := by
        have h1 : (pre ++ [y, x] ++ suf)[i]? = some p := by
          rw [List.append_assoc, List.getElem?_append_left hlt, hpreEq, hiEq,
            List.getElem?_append_right le_rfl]; simp
        exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h1)
      obtain ⟨r, hl, hp, hn⟩ := hpreLast p ps hpreEq
      refine ⟨r, by rw [hget]; exact hl, ?_, ?_⟩
      · cases hpsEq : ps with
        | nil =>
            have hi0 : i = 0 := by rw [hpsEq] at hiEq; simpa using hiEq
            subst hi0
            have h0 : (pre ++ [y, x] ++ suf)[0]? = some p := by
              rw [List.append_assoc, List.getElem?_append_left hlt, hpreEq, hpsEq]; simp
            rw [Nat.zero_sub, h0]
            simpa [hpsEq] using hp
        | cons q qs =>
            have hiLen : i = (q :: qs).length := by rw [hpsEq] at hiEq; exact hiEq
            have hprv : (pre ++ [y, x] ++ suf)[i - 1]? = (q :: qs).getLast? := by
              rw [List.append_assoc, List.getElem?_append_left (by omega), hpreEq, hpsEq,
                List.getElem?_append_left (by simp [hiLen])]
              have : i - 1 = (q :: qs).length - 1 := by rw [hiLen]
              rw [this, List.getLast?_eq_getElem?]
            rw [hprv]; simpa [hpsEq] using hp
      · have hnxt : (pre ++ [y, x] ++ suf)[i + 1]? = some y := by
          rw [hlast, List.append_assoc, List.getElem?_append_right le_rfl]; simp
        rw [hnxt]; exact hn
    · have hltInit : i < pre.dropLast.length := by simp; omega
      have hi1 : i < (pre ++ [x] ++ suf).length := by simp; omega
      obtain ⟨r1, hl1, hp1, hn1⟩ := hd i hi1
      have hget1 : (pre ++ [x] ++ suf)[i]'hi1 = pre.dropLast[i]'hltInit := by
        simp [List.getElem_append_left, hlt, List.getElem_dropLast]
      have hget2 : (pre ++ [y, x] ++ suf)[i]'hi = pre.dropLast[i]'hltInit := by
        simp [List.getElem_append_left, hlt, List.getElem_dropLast]
      rw [hget1] at hl1
      obtain ⟨r2, hl2, hp2, hn2⟩ := hpreInit (pre.dropLast[i]'hltInit) (List.getElem_mem hltInit) r1 hl1
      refine ⟨r2, by rw [hget2]; exact hl2, ?_, ?_⟩
      · have hpEq : (pre ++ [y, x] ++ suf)[i - 1]? = (pre ++ [x] ++ suf)[i - 1]? := by
          rw [List.append_assoc, List.append_assoc,
            List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        rw [hpEq]; exact hp2.trans hp1
      · have hnEq : (pre ++ [y, x] ++ suf)[i + 1]? = (pre ++ [x] ++ suf)[i + 1]? := by
          rw [List.append_assoc, List.append_assoc,
            List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        rw [hnEq]; exact hn2.trans hn1
  · by_cases hyIdx : i = pre.length
    · subst hyIdx
      have hget : (pre ++ [y, x] ++ suf)[pre.length]'hi = y := by
        have h1 : (pre ++ [y, x] ++ suf)[pre.length]? = some y := by
          rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
        exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h1)
      obtain ⟨r, hl, hp, hn⟩ := hy
      refine ⟨r, by rw [hget]; exact hl, ?_, ?_⟩
      · cases hpreEq : pre with
        | nil => simpa [hpreEq] using hp
        | cons p ps =>
            have hprv : ((p :: ps) ++ [y, x] ++ suf)[(p :: ps).length - 1]? = (p :: ps).getLast? := by
              rw [List.append_assoc, List.getElem?_append_left (by simp)]
              simp [List.getLast?_eq_getElem?]
            rw [hprv]; simpa [hpreEq] using hp
      · have hnxt : (pre ++ [y, x] ++ suf)[pre.length + 1]? = some x := by
          rw [List.append_assoc, List.getElem?_append_right (by omega)]
          have : pre.length + 1 - pre.length = 1 := by omega
          simp [this]
        rw [hnxt]; exact hn
    · by_cases hxIdx : i = pre.length + 1
      · subst hxIdx
        have hget : (pre ++ [y, x] ++ suf)[pre.length + 1]'hi = x := by
          have h1 : (pre ++ [y, x] ++ suf)[pre.length + 1]? = some x := by
            rw [List.append_assoc, List.getElem?_append_right (by omega)]
            have : pre.length + 1 - pre.length = 1 := by omega
            simp [this]
          exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h1)
        obtain ⟨r, hl, hp, hn⟩ := hx
        refine ⟨r, by rw [hget]; exact hl, ?_, ?_⟩
        · have hprv : (pre ++ [y, x] ++ suf)[pre.length + 1 - 1]? = some y := by
            rw [Nat.add_sub_cancel, List.append_assoc, List.getElem?_append_right le_rfl]; simp
          rw [hprv]; exact hp
        · have hnxt : (pre ++ [y, x] ++ suf)[pre.length + 1 + 1]? = suf.head? := by
            rw [List.getElem?_append_right (by simp)]
            have : pre.length + 1 + 1 - (pre ++ [y, x]).length = 0 := by simp
            rw [this, List.head?_eq_getElem?]
          rw [hnxt]; exact hn
      · let j := i - (pre.length + 2)
        have hjLt : j < suf.length := by omega
        have hi1 : pre.length + 1 + j < (pre ++ [x] ++ suf).length := by simp; omega
        obtain ⟨r1, hl1, hp1, hn1⟩ := hd (pre.length + 1 + j) hi1
        have hget1 : (pre ++ [x] ++ suf)[pre.length + 1 + j]'hi1 = suf[j]'hjLt := by
          have h1 : (pre ++ [x] ++ suf)[pre.length + 1 + j]? = suf[j]? := by
            rw [List.getElem?_append_right (by simp)]
            simp
          rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hjLt] at h1
          exact Option.some.inj h1
        have hget2 : (pre ++ [y, x] ++ suf)[i]'hi = suf[j]'hjLt := by
          have h1 : (pre ++ [y, x] ++ suf)[i]? = suf[j]? := by
            rw [List.getElem?_append_right (by simp; omega)]
            congr 1; simp; omega
          rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hjLt] at h1
          exact Option.some.inj h1
        rw [hget1] at hl1
        obtain ⟨r2, hl2, hp2, hn2⟩ := hsuf (suf[j]'hjLt) (List.getElem_mem hjLt) r1 hl1
        refine ⟨r2, by rw [hget2]; exact hl2, ?_, ?_⟩
        · have hpEq : (pre ++ [y, x] ++ suf)[i - 1]? = (pre ++ [x] ++ suf)[pre.length + 1 + j - 1]? := by
            by_cases hj0 : j = 0
            · have hi2 : i - 1 = pre.length + 1 := by omega
              have hj1 : pre.length + 1 + j - 1 = pre.length := by omega
              rw [hi2, hj1, List.append_assoc, List.append_assoc,
                List.getElem?_append_right (by omega), List.getElem?_append_right le_rfl]
              have : pre.length + 1 - pre.length = 1 := by omega
              simp [this]
            · rw [List.getElem?_append_right (by simp; omega),
                List.getElem?_append_right (by simp; omega)]
              congr 1; simp; omega
          rw [hpEq]; exact hp2.trans hp1
        · have hnEq : (pre ++ [y, x] ++ suf)[i + 1]? = (pre ++ [x] ++ suf)[pre.length + 1 + j + 1]? := by
            rw [List.getElem?_append_right (by simp; omega),
              List.getElem?_append_right (by simp; omega)]
            congr 1; simp; omega
          rw [hnEq]; exact hn2.trans hn1

/-- General DLL unlink: removing `x` from `pre ++ [x] ++ suf`. -/
theorem DLLAt.remove {h1 h2 : Rows} {pre suf : List ℕ} {x : ℕ}
    (hd : DLLAt h1 (pre ++ [x] ++ suf))
    (hpreLast : ∀ p ps, pre = ps ++ [p] →
      ∃ r, h2.lookup p = some r ∧
        r prevField = optPtr (if ps = [] then some p else ps.getLast?) ∧
        r nextField = optPtr suf.head?)
    (hsuf0 : ∀ s ss, suf = s :: ss →
      ∃ r, h2.lookup s = some r ∧
        r prevField = optPtr (if pre = [] then some s else pre.getLast?) ∧
        r nextField = optPtr ss.head?)
    (hpreInit : ∀ a ∈ pre.dropLast, ∀ r1, h1.lookup a = some r1 →
      ∃ r2, h2.lookup a = some r2 ∧ r2 prevField = r1 prevField ∧ r2 nextField = r1 nextField)
    (hsufTail : ∀ a ∈ suf.drop 1, ∀ r1, h1.lookup a = some r1 →
      ∃ r2, h2.lookup a = some r2 ∧ r2 prevField = r1 prevField ∧ r2 nextField = r1 nextField) :
    DLLAt h2 (pre ++ suf) := by
  intro i hi
  have hlen : i < pre.length + suf.length := by simpa using hi
  by_cases hlt : i < pre.length
  · by_cases hlast : i + 1 = pre.length
    · have hne : pre ≠ [] := by intro h; simp [h] at hlt
      let ps := pre.dropLast
      let p := pre.getLast hne
      have hpreEq : pre = ps ++ [p] := (List.dropLast_append_getLast hne).symm
      have hiEq : i = ps.length := by
        have : pre.length = ps.length + 1 := by rw [hpreEq]; simp
        omega
      have hget : (pre ++ suf)[i]'hi = p := by
        have h1 : (pre ++ suf)[i]? = some p := by
          rw [List.getElem?_append_left hlt, hpreEq, hiEq, List.getElem?_append_right le_rfl]; simp
        exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h1)
      obtain ⟨r, hl, hp, hn⟩ := hpreLast p ps hpreEq
      refine ⟨r, by rw [hget]; exact hl, ?_, ?_⟩
      · cases hpsEq : ps with
        | nil =>
            have hi0 : i = 0 := by simp [hpsEq] at hiEq; exact hiEq
            subst hi0
            have h0 : (pre ++ suf)[0]? = some p := by
              rw [List.getElem?_append_left hlt, hpreEq, hpsEq]; simp
            rw [Nat.zero_sub, h0]
            simpa [hpsEq] using hp
        | cons q qs =>
            have hiLen : i = (q :: qs).length := by rw [hpsEq] at hiEq; exact hiEq
            have hprv : (pre ++ suf)[i - 1]? = (q :: qs).getLast? := by
              rw [List.getElem?_append_left (by omega), hpreEq, hpsEq,
                List.getElem?_append_left (by simp [hiLen])]
              have : i - 1 = (q :: qs).length - 1 := by rw [hiLen]
              rw [this, List.getLast?_eq_getElem?]
            rw [hprv]; simpa [hpsEq] using hp
      · have hnxt : (pre ++ suf)[i + 1]? = suf.head? := by
          rw [hlast, List.getElem?_append_right le_rfl]
          simp [List.head?_eq_getElem?]
        rw [hnxt]; exact hn
    · have hltInit : i < pre.dropLast.length := by simp; omega
      have hi1 : i < (pre ++ [x] ++ suf).length := by simp; omega
      obtain ⟨r1, hl1, hp1, hn1⟩ := hd i hi1
      have hget1 : (pre ++ [x] ++ suf)[i]'hi1 = pre.dropLast[i]'hltInit := by
        simp [List.getElem_append_left, hlt, List.getElem_dropLast]
      have hget2 : (pre ++ suf)[i]'hi = pre.dropLast[i]'hltInit := by
        simp [List.getElem_append_left, hlt, List.getElem_dropLast]
      rw [hget1] at hl1
      obtain ⟨r2, hl2, hp2, hn2⟩ := hpreInit (pre.dropLast[i]'hltInit) (List.getElem_mem hltInit) r1 hl1
      refine ⟨r2, by rw [hget2]; exact hl2, ?_, ?_⟩
      · have hpEq : (pre ++ suf)[i - 1]? = (pre ++ [x] ++ suf)[i - 1]? := by
          rw [List.append_assoc, List.getElem?_append_left (by omega),
            List.getElem?_append_left (by omega)]
        rw [hpEq]; exact hp2.trans hp1
      · have hnEq : (pre ++ suf)[i + 1]? = (pre ++ [x] ++ suf)[i + 1]? := by
          rw [List.append_assoc, List.getElem?_append_left (by omega),
            List.getElem?_append_left (by omega)]
        rw [hnEq]; exact hn2.trans hn1
  · by_cases hs0 : i = pre.length
    · subst hs0
      have hsufNe : suf ≠ [] := by intro h; simp [h] at hlen
      cases suf with
      | nil => exact (hsufNe rfl).elim
      | cons s ss =>
          have hget : (pre ++ s :: ss)[pre.length]'hi = s := by
            have h1 : (pre ++ s :: ss)[pre.length]? = some s := by
              rw [List.getElem?_append_right le_rfl]; simp
            exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans h1)
          obtain ⟨r, hl, hp, hn⟩ := hsuf0 s ss rfl
          refine ⟨r, by rw [hget]; exact hl, ?_, ?_⟩
          · cases hpreEq : pre with
            | nil => simpa [hpreEq] using hp
            | cons p ps =>
                have hprv : ((p :: ps) ++ s :: ss)[(p :: ps).length - 1]? = (p :: ps).getLast? := by
                  rw [List.getElem?_append_left (by simp)]
                  simp [List.getLast?_eq_getElem?]
                rw [hprv]; simpa [hpreEq] using hp
          · have hnxt : (pre ++ s :: ss)[pre.length + 1]? = ss.head? := by
              rw [List.getElem?_append_right (by omega)]
              have : pre.length + 1 - pre.length = 1 := by omega
              rw [this]; simp [List.head?_eq_getElem?]
            rw [hnxt]; exact hn
    · let j := i - pre.length
      have hjPos : 1 ≤ j := by omega
      have hjLt : j < suf.length := by omega
      have hi1 : pre.length + 1 + j < (pre ++ [x] ++ suf).length := by simp; omega
      obtain ⟨r1, hl1, hp1, hn1⟩ := hd (pre.length + 1 + j) hi1
      have hget1 : (pre ++ [x] ++ suf)[pre.length + 1 + j]'hi1 = suf[j]'hjLt := by
        have h1 : (pre ++ [x] ++ suf)[pre.length + 1 + j]? = suf[j]? := by
          rw [List.getElem?_append_right (by simp)]
          simp
        rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hjLt] at h1
        exact Option.some.inj h1
      have hget2 : (pre ++ suf)[i]'hi = suf[j]'hjLt := by
        have h1 : (pre ++ suf)[i]? = suf[j]? := by
          rw [List.getElem?_append_right (by omega)]
        rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hjLt] at h1
        exact Option.some.inj h1
      have hmemDrop : suf[j]'hjLt ∈ suf.drop 1 := by
        have : suf[j]'hjLt = (suf.drop 1)[j - 1]'(by simp; omega) := by
          simp; congr 1; omega
        rw [this]; exact List.getElem_mem _
      rw [hget1] at hl1
      obtain ⟨r2, hl2, hp2, hn2⟩ := hsufTail (suf[j]'hjLt) hmemDrop r1 hl1
      refine ⟨r2, by rw [hget2]; exact hl2, ?_, ?_⟩
      · have hpEq : (pre ++ suf)[i - 1]? = (pre ++ [x] ++ suf)[pre.length + 1 + j - 1]? := by
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
          congr 1; simp; omega
        rw [hpEq]; exact hp2.trans hp1
      · have hnEq : (pre ++ suf)[i + 1]? = (pre ++ [x] ++ suf)[pre.length + 1 + j + 1]? := by
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
          congr 1; simp; omega
        rw [hnEq]; exact hn2.trans hn1

/-- Non-DLL fields (`2..9`) of a single stored item record. -/
def ItemStored (owned : Rows) (hostAddr : ℕ) (it : Item) : Prop :=
  ∃ row, owned.lookup it.addr = some row ∧
    row parentField = .ptr hostAddr ∧
    row child0Field = .nil ∧ row child1Field = .nil ∧
    row child2Field = .nil ∧ row child3Field = .nil ∧
    row lowField = .scalar it.key ∧ row highField = .scalar it.key ∧
    row payloadField = it.payload

/-- Non-DLL fields (`2..9`) of every tree node and item in `t`. -/
def NTree.NodesStored (owned : Rows) : {h : ℕ} → ℕ → NTree h → Prop
  | 0, parAddr, t =>
      (∃ row, owned.lookup t.addr = some row ∧
        row parentField = .ptr parAddr ∧
        row child0Field = .nil ∧ row child1Field = .nil ∧
        row child2Field = .nil ∧ row child3Field = .nil ∧
        row item0Field = optPtr (t.items[0]?.map Item.addr) ∧
        row item1Field = optPtr (t.items[1]?.map Item.addr) ∧
        row item2Field = optPtr (t.items[2]?.map Item.addr)) ∧
      (∀ it ∈ t.items, ItemStored owned t.addr it)
  | _ + 1, parAddr, t =>
      (∃ row, owned.lookup t.addr = some row ∧
        row parentField = .ptr parAddr ∧
        row child0Field = optPtr (t.children[0]?.map NTree.rootAddr) ∧
        row child1Field = optPtr (t.children[1]?.map NTree.rootAddr) ∧
        row child2Field = optPtr (t.children[2]?.map NTree.rootAddr) ∧
        row child3Field = optPtr (t.children[3]?.map NTree.rootAddr) ∧
        row item0Field = optPtr (t.items[0]?.map Item.addr) ∧
        row item1Field = optPtr (t.items[1]?.map Item.addr) ∧
        row item2Field = optPtr (t.items[2]?.map Item.addr)) ∧
      (∀ it ∈ t.items, ItemStored owned t.addr it) ∧
      (∀ c ∈ t.children, NTree.NodesStored owned t.addr c)

/-- Agreement on non-DLL fields (`2..9`) suffices to preserve `ItemStored` and `NodesStored`. -/
def AgreeStruct (h1 h2 : Rows) (a : ℕ) : Prop :=
  ∀ r1, h1.lookup a = some r1 →
    ∃ r2, h2.lookup a = some r2 ∧ ∀ f : Fields, 2 ≤ f.val → r2 f = r1 f

theorem agreeStruct_of_lookup_eq {h1 h2 : Rows} {a : ℕ} (heq : h2.lookup a = h1.lookup a) :
    AgreeStruct h1 h2 a :=
  fun r1 hr1 => ⟨r1, heq.trans hr1, fun _ _ => rfl⟩

theorem ItemStored.congr {h1 h2 : Rows} {host : ℕ} {it : Item}
    (hs : ItemStored h1 host it) (hag : AgreeStruct h1 h2 it.addr) :
    ItemStored h2 host it := by
  obtain ⟨r1, hl1, hp, hc0, hc1, hc2, hc3, hlo, hhi, hpay⟩ := hs
  obtain ⟨r2, hl2, hf⟩ := hag r1 hl1
  exact ⟨r2, hl2,
    (hf parentField (by decide)).trans hp,
    (hf child0Field (by decide)).trans hc0,
    (hf child1Field (by decide)).trans hc1,
    (hf child2Field (by decide)).trans hc2,
    (hf child3Field (by decide)).trans hc3,
    (hf lowField (by decide)).trans hlo,
    (hf highField (by decide)).trans hhi,
    (hf payloadField (by decide)).trans hpay⟩

theorem NTree.NodesStored.congr {h1 h2 : Rows} : ∀ {h : ℕ} {par : ℕ} {t : NTree h},
    t.NodesStored h1 par → (∀ a ∈ t.allAddrs, AgreeStruct h1 h2 a) → t.NodesStored h2 par
  | 0, par, t, hs, hag => by
      obtain ⟨⟨r1, hl1, hp, hc0, hc1, hc2, hc3, hi0, hi1, hi2⟩, hits⟩ := hs
      have hrootMem : t.addr ∈ t.allAddrs := by
        simp [allAddrs, allNodeAddrs, nodeLevels, levelAt]
      obtain ⟨r2, hl2, hf⟩ := hag t.addr hrootMem r1 hl1
      refine ⟨⟨r2, hl2,
        (hf parentField (by decide)).trans hp,
        (hf child0Field (by decide)).trans hc0,
        (hf child1Field (by decide)).trans hc1,
        (hf child2Field (by decide)).trans hc2,
        (hf child3Field (by decide)).trans hc3,
        (hf item0Field (by decide)).trans hi0,
        (hf item1Field (by decide)).trans hi1,
        (hf item2Field (by decide)).trans hi2⟩, ?_⟩
      intro it hit
      apply (hits it hit).congr
      apply hag it.addr
      exact List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, rfl⟩)
  | h + 1, par, t, hs, hag => by
      obtain ⟨⟨r1, hl1, hp, hc0, hc1, hc2, hc3, hi0, hi1, hi2⟩, hits, hch⟩ := hs
      have hrootMem : t.addr ∈ t.allAddrs :=
        List.mem_append_right _ ((mem_allNodeAddrs_branch t t.addr).mpr (.inl rfl))
      obtain ⟨r2, hl2, hf⟩ := hag t.addr hrootMem r1 hl1
      refine ⟨⟨r2, hl2,
        (hf parentField (by decide)).trans hp,
        (hf child0Field (by decide)).trans hc0,
        (hf child1Field (by decide)).trans hc1,
        (hf child2Field (by decide)).trans hc2,
        (hf child3Field (by decide)).trans hc3,
        (hf item0Field (by decide)).trans hi0,
        (hf item1Field (by decide)).trans hi1,
        (hf item2Field (by decide)).trans hi2⟩, ?_, ?_⟩
      · intro it hit
        apply (hits it hit).congr
        apply hag it.addr
        refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
        exact (interleave_mem_iff (t.children.map NTree.inOrder) t.items (by simp [t.hlen]) it).mpr (.inl hit)
      · intro c hc
        apply NodesStored.congr (hch c hc)
        intro a ha
        apply hag a
        rcases List.mem_append.mp ha with hai | han
        · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hai
          refine List.mem_append_left _ (List.mem_map.mpr ⟨it, ?_, rfl⟩)
          exact (interleave_mem_iff (t.children.map NTree.inOrder) t.items (by simp [t.hlen]) it).mpr
            (.inr ⟨c.inOrder, List.mem_map.mpr ⟨c, hc, rfl⟩, hit⟩)
        · exact List.mem_append_right _ ((mem_allNodeAddrs_branch t a).mpr (.inr ⟨c, hc, han⟩))

/-! #### Zipper (`NPath`) for localized updates and search -/

inductive NPath : ℕ → ℕ → Type where
  | top {h : ℕ} : NPath h h
  | up {h H : ℕ} (addr : ℕ)
      (leftItems rightItems : List Item)
      (leftChildren rightChildren : List (NTree h))
      (hlenL : leftChildren.length = leftItems.length)
      (hlenR : rightChildren.length = rightItems.length)
      (hlo : 1 ≤ leftItems.length + rightItems.length)
      (hhi : leftItems.length + rightItems.length ≤ 3)
      (outer : NPath (h + 1) H) : NPath h H

def NPath.plug : {h H : ℕ} → NPath h H → NTree h → NTree H
  | _, _, .top, focus => focus
  | _, _, .up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer, focus =>
      let nd : NTree (_ + 1) := ⟨addr, lIts ++ rIts, lCs ++ [focus] ++ rCs,
        by simp [hlo], by simp [hhi], by simp; omega⟩
      outer.plug nd

def NPath.parentOf {h H : ℕ} (ctx : NPath h H) (focusAddr : ℕ) : ℕ :=
  match ctx with
  | .top => focusAddr
  | .up addr _ _ _ _ _ _ _ _ _ => addr

def NPath.rootOf : {h H : ℕ} → NPath h H → ℕ → ℕ
  | _, _, .top, focusAddr => focusAddr
  | _, _, .up addr _ _ _ _ _ _ _ _ outer, _ => outer.rootOf addr

def NPath.leftInOrder : {h H : ℕ} → NPath h H → List Item
  | _, _, .top => []
  | _, _, .up _ lIts _ lCs _ _ _ _ _ outer =>
      outer.leftInOrder ++ interleavePrefix (lCs.map NTree.inOrder) lIts

def NPath.rightInOrder : {h H : ℕ} → NPath h H → List Item
  | _, _, .top => []
  | _, _, .up _ _ rIts _ rCs _ _ _ _ outer =>
      interleaveSuffix rIts (rCs.map NTree.inOrder) ++ outer.rightInOrder

def NPath.leftLevel (d : ℕ) : {h H : ℕ} → NPath h H → List ℕ
  | _, _, .top => []
  | _, _, .up _ _ _ lCs _ _ _ _ _ outer =>
      outer.leftLevel d ++ lCs.flatMap (NTree.levelAt d)

def NPath.rightLevel (d : ℕ) : {h H : ℕ} → NPath h H → List ℕ
  | _, _, .top => []
  | _, _, .up _ _ _ _ rCs _ _ _ _ outer =>
      rCs.flatMap (NTree.levelAt d) ++ outer.rightLevel d

def NPath.upperLevel (d : ℕ) : {h H : ℕ} → NPath h H → List ℕ
  | _, _, .top => []
  | h, _, .up addr _ _ _ _ _ _ _ _ outer =>
      if d = h + 1 then outer.leftLevel d ++ [addr] ++ outer.rightLevel d
      else outer.upperLevel d

def NPath.credit : {h H : ℕ} → NPath h H → ℕ
  | _, _, .top => 0
  | _, _, .up _ lIts rIts lCs rCs _ _ _ _ outer =>
      degreeCredit (lIts.length + rIts.length + 1) +
        (lCs.map NTree.credit).sum + (rCs.map NTree.credit).sum + outer.credit

def NPath.NodesStored (owned : Rows) : {h H : ℕ} → NPath h H → ℕ → Prop
  | _, _, .top, _ => True
  | _, _, .up addr lIts rIts lCs rCs _ _ _ _ outer, focusAddr =>
      let its := lIts ++ rIts
      let cs := lCs.map NTree.rootAddr ++ [focusAddr] ++ rCs.map NTree.rootAddr
      (∃ row, owned.lookup addr = some row ∧
        row parentField = .ptr (outer.parentOf addr) ∧
        row child0Field = optPtr cs[0]? ∧
        row child1Field = optPtr cs[1]? ∧
        row child2Field = optPtr cs[2]? ∧
        row child3Field = optPtr cs[3]? ∧
        row item0Field = optPtr (its[0]?.map Item.addr) ∧
        row item1Field = optPtr (its[1]?.map Item.addr) ∧
        row item2Field = optPtr (its[2]?.map Item.addr)) ∧
      (∀ it ∈ its, ItemStored owned addr it) ∧
      (∀ c ∈ lCs, c.NodesStored owned addr) ∧
      (∀ c ∈ rCs, c.NodesStored owned addr) ∧
      outer.NodesStored owned addr

theorem NPath.plug_rootAddr : ∀ {h H : ℕ} (ctx : NPath h H) (focus : NTree h),
    (ctx.plug focus).rootAddr = ctx.rootOf focus.rootAddr
  | _, _, .top, _ => rfl
  | _, _, .up _ _ _ _ _ _ _ _ _ outer, _ => outer.plug_rootAddr _

theorem NPath.plug_inOrder : ∀ {h H : ℕ} (ctx : NPath h H) (focus : NTree h),
    (ctx.plug focus).inOrder = ctx.leftInOrder ++ focus.inOrder ++ ctx.rightInOrder
  | _, _, .top, focus => by simp [plug, leftInOrder, rightInOrder]
  | h, _, .up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer, focus => by
      let nd : NTree (h + 1) := ⟨addr, lIts ++ rIts, lCs ++ [focus] ++ rCs,
        by simp [hlo], by simp [hhi], by simp; omega⟩
      change (outer.plug nd).inOrder = _
      rw [NPath.plug_inOrder outer nd]
      have hmid : nd.inOrder =
          interleavePrefix (lCs.map NTree.inOrder) lIts ++ focus.inOrder ++
          interleaveSuffix rIts (rCs.map NTree.inOrder) := by
        change interleave ((lCs ++ [focus] ++ rCs).map NTree.inOrder) (lIts ++ rIts) = _
        rw [List.map_append, List.map_append, List.map_singleton]
        exact interleave_split _ _ _ _ _ (by simp [hlenL]) (by simp [hlenR])
      rw [hmid]
      simp [leftInOrder, rightInOrder, List.append_assoc]

theorem NPath.plug_levelAt_le : ∀ {h H : ℕ} (ctx : NPath h H) (focus : NTree h) {d : ℕ},
    d ≤ h → (ctx.plug focus).levelAt d = ctx.leftLevel d ++ focus.levelAt d ++ ctx.rightLevel d
  | _, _, .top, focus, _, _ => by simp [plug, leftLevel, rightLevel]
  | h, _, .up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer, focus, d, hd => by
      let nd : NTree (h + 1) := ⟨addr, lIts ++ rIts, lCs ++ [focus] ++ rCs,
        by simp [hlo], by simp [hhi], by simp; omega⟩
      change (outer.plug nd).levelAt d = _
      rw [NPath.plug_levelAt_le outer nd (by omega)]
      have hne : d ≠ h + 1 := by omega
      have hmid : nd.levelAt d =
          lCs.flatMap (NTree.levelAt d) ++ focus.levelAt d ++ rCs.flatMap (NTree.levelAt d) := by
        simp [nd, NTree.levelAt, hne, List.flatMap_append]
      rw [hmid]
      simp [leftLevel, rightLevel, List.append_assoc]

theorem NPath.plug_levelAt_gt : ∀ {h H : ℕ} (ctx : NPath h H) (focus : NTree h) {d : ℕ},
    h < d → (ctx.plug focus).levelAt d = ctx.upperLevel d
  | _, _, .top, focus, d, hd => by
      simp [plug, upperLevel, NTree.levelAt_gt focus hd]
  | h, _, .up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer, focus, d, hd => by
      let nd : NTree (h + 1) := ⟨addr, lIts ++ rIts, lCs ++ [focus] ++ rCs,
        by simp [hlo], by simp [hhi], by simp; omega⟩
      change (outer.plug nd).levelAt d = _
      by_cases eq : d = h + 1
      · subst d
        rw [NPath.plug_levelAt_le outer nd le_rfl, NTree.levelAt_self nd]
        simp [nd, upperLevel, NTree.rootAddr]
      · rw [NPath.plug_levelAt_gt outer nd (by omega)]
        simp [upperLevel, eq]

theorem NPath.plug_credit : ∀ {h H : ℕ} (ctx : NPath h H) (focus : NTree h),
    (ctx.plug focus).credit = ctx.credit + focus.credit
  | _, _, .top, focus => by simp [plug, credit]
  | h, _, .up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer, focus => by
      let nd : NTree (h + 1) := ⟨addr, lIts ++ rIts, lCs ++ [focus] ++ rCs,
        by simp [hlo], by simp [hhi], by simp; omega⟩
      change (outer.plug nd).credit = _
      rw [NPath.plug_credit outer nd]
      change outer.credit + (degreeCredit ((lIts ++ rIts).length + 1) +
        ((lCs ++ [focus] ++ rCs).map NTree.credit).sum) = _
      simp only [List.length_append, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, credit]
      omega

theorem NPath.NodesStored_plug : ∀ {h H : ℕ} (owned : Rows) (ctx : NPath h H) (focus : NTree h),
    (ctx.plug focus).NodesStored owned (ctx.rootOf focus.rootAddr) ↔
      ctx.NodesStored owned focus.rootAddr ∧ focus.NodesStored owned (ctx.parentOf focus.rootAddr)
  | _, _, owned, .top, focus => by simp [plug, rootOf, parentOf, NodesStored]
  | h, _, owned, .up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer, focus => by
      let nd : NTree (h + 1) := ⟨addr, lIts ++ rIts, lCs ++ [focus] ++ rCs,
        by simp [hlo], by simp [hhi], by simp; omega⟩
      change (outer.plug nd).NodesStored owned (outer.rootOf nd.rootAddr) ↔ _
      rw [NPath.NodesStored_plug owned outer nd]
      have hmapCs : ∀ j : ℕ, (nd.children[j]?.map NTree.rootAddr) =
          (lCs.map NTree.rootAddr ++ [focus.rootAddr] ++ rCs.map NTree.rootAddr)[j]? := by
        intro j
        rw [← List.getElem?_map]
        simp [nd, List.map_append]
      have hrootNd : nd.rootAddr = addr := rfl
      constructor
      · rintro ⟨hout, hnode, hits, hch⟩
        have hf : focus.NodesStored owned addr := hch focus (by simp [nd])
        refine ⟨⟨?_, hits, fun c hc => hch c (by simp [nd, hc]), fun c hc => hch c (by simp [nd, hc]), hout⟩, hf⟩
        simpa only [hrootNd, hmapCs] using hnode
      · rintro ⟨⟨hnode, hits, hlch, hrch, hout⟩, hf⟩
        refine ⟨hout, ?_, hits, ?_⟩
        · simpa only [hrootNd, hmapCs] using hnode
        · intro c hc
          simp only [nd, List.mem_append, List.mem_singleton] at hc
          rcases hc with (hl | rfl) | hr
          · exact hlch c hl
          · exact hf
          · exact hrch c hr

/-! #### Main Physical Representation (`Tree24Model` and `Tree24Rep`) & Bridges to `FingerTree24` -/

/-- Exact physical representation tracking the full list of stored `Item`s (with
stable item addresses), root address, potential `phi`, and exact owned 10-field heap. -/
def Tree24Model (root : ℕ) (items : List Item) (phi : ℕ) (owned : Rows) : Prop :=
  ∃ (H : ℕ) (t : NTree H),
    t.rootAddr = root ∧
    t.inOrder = items ∧
    t.allAddrs.Nodup ∧
    List.Pairwise (· < ·) (items.map Item.key) ∧
    owned.keys = t.allAddrs.toFinset ∧
    t.NodesStored owned t.rootAddr ∧
    DLLAt owned (t.inOrder.map Item.addr) ∧
    (∀ d ≤ H, DLLAt owned (t.levelAt d)) ∧
    phi = t.credit

/-- Public `(key, payload)` physical representation matching `FingerTree24`'s
endpoint signature. -/
def Tree24Rep (root leftEnd rightEnd : ℕ) (xs : List (ℝ × Word))
    (phi : ℕ) (owned : Rows) : Prop :=
  ∃ items : List Item,
    items.map (fun it => (it.key, it.payload)) = xs ∧
    items.head?.map Item.addr = some leftEnd ∧
    items.getLast?.map Item.addr = some rightEnd ∧
    Tree24Model root items phi owned

theorem Tree24Model.nonempty {root items phi owned}
    (h : Tree24Model root items phi owned) : items ≠ [] := by
  obtain ⟨_, t, _, rfl, _⟩ := h
  exact t.inOrder_nonempty

theorem Tree24Model.card_le {root items phi owned}
    (h : Tree24Model root items phi owned) : owned.keys.card ≤ 2 * items.length := by
  obtain ⟨_, t, _, rfl, hnd, _, hkeys, _⟩ := h
  rw [hkeys, List.toFinset_card_of_nodup hnd]
  exact t.allAddrs_length_le

private theorem optPtr_ptr_mem {o : Option ℕ} {a : ℕ} (h : optPtr o = .ptr a) : o = some a := by
  cases o with
  | none => simp [optPtr] at h
  | some b => simp [optPtr] at h; subst h; rfl

private theorem list_getElem?_mem {α : Type*} {xs : List α} {i : ℕ} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  have hi : i < xs.length := by
    by_contra! hge; simp [List.getElem?_eq_none hge] at h
  have : xs[i] = a := by simpa [List.getElem?_eq_getElem hi] using h
  rw [← this]; exact List.getElem_mem hi

private theorem closed_ptrs_of_nodesStored {owned : Rows} {H : ℕ} (t : NTree H)
    (hkeys : owned.keys = t.allAddrs.toFinset)
    (hnodes : t.NodesStored owned t.rootAddr)
    (hdllI : DLLAt owned (t.inOrder.map Item.addr))
    (hdllN : ∀ d ≤ H, DLLAt owned (t.levelAt d)) :
    closed_ptrs owned := by
  have mem_keys_iff : ∀ a, a ∈ owned.keys ↔ a ∈ t.allAddrs := fun a => by
    rw [hkeys, List.mem_toFinset]
  have item_closed : ∀ {host : ℕ} {it : Item}, host ∈ t.allNodeAddrs →
      it.addr ∈ t.allItemAddrs → ItemStored owned host it →
      ∀ row, owned.lookup it.addr = some row →
        ∀ f : Fields, f ≠ payloadField → ∀ a, row f = .ptr a → a ∈ owned.keys := by
    intro host it hhost hitMem hst row hlk f hfne a hfa
    obtain ⟨r0, hl0, hp, hc0, hc1, hc2, hc3, hlo, hhi, _⟩ := hst
    have hreq : row = r0 := Option.some.inj (hlk.symm.trans hl0)
    subst hreq
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hitMem
    obtain ⟨rD, hlD, hprv, hnxt⟩ := hdllI idx hidx
    change (t.inOrder.map Item.addr)[idx] = it.addr at hget
    rw [hget] at hlD
    have hreq2 : row = rD := Option.some.inj (hlk.symm.trans hlD)
    subst hreq2
    fin_cases f
    · change row prevField = .ptr a at hfa; rw [hprv] at hfa
      exact (mem_keys_iff a).mpr (List.mem_append_left _ (list_getElem?_mem (optPtr_ptr_mem hfa)))
    · change row nextField = .ptr a at hfa; rw [hnxt] at hfa
      exact (mem_keys_iff a).mpr (List.mem_append_left _ (list_getElem?_mem (optPtr_ptr_mem hfa)))
    · change row parentField = .ptr a at hfa; rw [hp] at hfa; cases hfa
      exact (mem_keys_iff host).mpr (List.mem_append_right _ hhost)
    · change row child0Field = .ptr a at hfa; rw [hc0] at hfa; cases hfa
    · change row child1Field = .ptr a at hfa; rw [hc1] at hfa; cases hfa
    · change row child2Field = .ptr a at hfa; rw [hc2] at hfa; cases hfa
    · change row child3Field = .ptr a at hfa; rw [hc3] at hfa; cases hfa
    · change row lowField = .ptr a at hfa; rw [hlo] at hfa; cases hfa
    · change row highField = .ptr a at hfa; rw [hhi] at hfa; cases hfa
    · exact (hfne rfl).elim
  suffices ∀ {h : ℕ} (sub : NTree h) (par : ℕ),
      par ∈ t.allNodeAddrs →
      (∀ x ∈ sub.allItemAddrs, x ∈ t.allItemAddrs) →
      (∀ x ∈ sub.allNodeAddrs, x ∈ t.allNodeAddrs) →
      (∀ d ≤ h, ∀ x ∈ sub.levelAt d, x ∈ t.levelAt d) →
      sub.NodesStored owned par →
      ∀ i ∈ sub.allAddrs, ∀ row, owned.lookup i = some row →
        ∀ f : Fields, f ≠ payloadField → ∀ a, row f = .ptr a → a ∈ owned.keys by
    intro i row hlk f hfne a hfa
    have hi : i ∈ t.allAddrs := (mem_keys_iff i).mp (Finmap.mem_of_lookup_eq_some hlk)
    have hrootMem : t.rootAddr ∈ t.allNodeAddrs :=
      (t.mem_allNodeAddrs_iff t.rootAddr).mpr ⟨H, le_rfl, by rw [t.levelAt_self]; simp⟩
    exact this t t.rootAddr hrootMem (fun _ h => h) (fun _ h => h) (fun _ _ _ h => h) hnodes i hi row hlk f hfne a hfa
  intro h
  induction h with
  | zero =>
      intro sub par hpar hsubI hsubN hsubL hst i hi row hlk f hfne a hfa
      obtain ⟨⟨r0, hl0, hp, hc0, hc1, hc2, hc3, hi0, hi1, _⟩, hits⟩ := hst
      rcases List.mem_append.mp hi with hiI | hiN
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hiI
        exact item_closed (hsubN sub.addr (by simp [NTree.allNodeAddrs, NTree.nodeLevels, NTree.levelAt]))
          (hsubI it.addr (List.mem_map.mpr ⟨it, hit, rfl⟩)) (hits it hit) row hlk f hfne a hfa
      · have heq : i = sub.addr := by simpa [NTree.allNodeAddrs, NTree.nodeLevels, NTree.levelAt] using hiN
        subst heq
        have hreq : row = r0 := Option.some.inj (hlk.symm.trans hl0)
        subst hreq
        have hmemL : sub.addr ∈ t.levelAt 0 := hsubL 0 le_rfl sub.addr (by simp [NTree.levelAt])
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemL
        obtain ⟨rD, hlD, hprv, hnxt⟩ := hdllN 0 (Nat.zero_le H) idx hidx
        rw [hget] at hlD
        have hreq2 : row = rD := Option.some.inj (hlk.symm.trans hlD)
        subst hreq2
        fin_cases f
        · change row prevField = .ptr a at hfa; rw [hprv] at hfa
          exact (mem_keys_iff a).mpr (List.mem_append_right _
            ((t.mem_allNodeAddrs_iff a).mpr ⟨0, Nat.zero_le H, list_getElem?_mem (optPtr_ptr_mem hfa)⟩))
        · change row nextField = .ptr a at hfa; rw [hnxt] at hfa
          exact (mem_keys_iff a).mpr (List.mem_append_right _
            ((t.mem_allNodeAddrs_iff a).mpr ⟨0, Nat.zero_le H, list_getElem?_mem (optPtr_ptr_mem hfa)⟩))
        · change row parentField = .ptr a at hfa; rw [hp] at hfa; cases hfa
          exact (mem_keys_iff par).mpr (List.mem_append_right _ hpar)
        · change row child0Field = .ptr a at hfa; rw [hc0] at hfa; cases hfa
        · change row child1Field = .ptr a at hfa; rw [hc1] at hfa; cases hfa
        · change row child2Field = .ptr a at hfa; rw [hc2] at hfa; cases hfa
        · change row child3Field = .ptr a at hfa; rw [hc3] at hfa; cases hfa
        · change row item0Field = .ptr a at hfa; rw [hi0] at hfa
          have hm := optPtr_ptr_mem hfa
          obtain ⟨it, hitEq, rfl⟩ := Option.map_eq_some_iff.mp hm
          exact (mem_keys_iff it.addr).mpr (List.mem_append_left _
            (hsubI it.addr (List.mem_map.mpr ⟨it, list_getElem?_mem hitEq, rfl⟩)))
        · change row item1Field = .ptr a at hfa; rw [hi1] at hfa
          have hm := optPtr_ptr_mem hfa
          obtain ⟨it, hitEq, rfl⟩ := Option.map_eq_some_iff.mp hm
          exact (mem_keys_iff it.addr).mpr (List.mem_append_left _
            (hsubI it.addr (List.mem_map.mpr ⟨it, list_getElem?_mem hitEq, rfl⟩)))
        · exact (hfne rfl).elim
  | succ h ih =>
      intro sub par hpar hsubI hsubN hsubL hst i hi row hlk f hfne a hfa
      obtain ⟨⟨r0, hl0, hp, hc0, hc1, hc2, hc3, hi0, hi1, _⟩, hits, hch⟩ := hst
      have hsubAddrN : sub.addr ∈ t.allNodeAddrs :=
        hsubN sub.addr ((sub.mem_allNodeAddrs_branch sub.addr).mpr (.inl rfl))
      have hchildI : ∀ c ∈ sub.children, ∀ x ∈ c.allItemAddrs, x ∈ t.allItemAddrs := by
        intro c hc x hx
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
        apply hsubI it.addr
        refine List.mem_map.mpr ⟨it, ?_, rfl⟩
        exact (interleave_mem_iff (sub.children.map NTree.inOrder) sub.items (by simp [sub.hlen]) it).mpr
          (.inr ⟨c.inOrder, List.mem_map.mpr ⟨c, hc, rfl⟩, hit⟩)
      have hchildN : ∀ c ∈ sub.children, ∀ x ∈ c.allNodeAddrs, x ∈ t.allNodeAddrs := by
        intro c hc x hx
        exact hsubN x ((sub.mem_allNodeAddrs_branch x).mpr (.inr ⟨c, hc, hx⟩))
      have hchildL : ∀ c ∈ sub.children, ∀ d ≤ h, ∀ x ∈ c.levelAt d, x ∈ t.levelAt d := by
        intro c hc d hd x hx
        apply hsubL d (by omega)
        have hne : d ≠ h + 1 := by omega
        simp only [NTree.levelAt, hne, ↓reduceIte, List.mem_flatMap]
        exact ⟨c, hc, hx⟩
      rcases List.mem_append.mp hi with hiI | hiN
      · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hiI
        rcases (interleave_mem_iff (sub.children.map NTree.inOrder) sub.items (by simp [sub.hlen]) it).mp hit with
          hrootIt | ⟨cs, hcs, hitCs⟩
        · exact item_closed hsubAddrN (hsubI it.addr (List.mem_map.mpr ⟨it, hit, rfl⟩))
            (hits it hrootIt) row hlk f hfne a hfa
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcs
          exact ih c sub.addr hsubAddrN (hchildI c hc) (hchildN c hc) (hchildL c hc)
            (hch c hc) it.addr (List.mem_append_left _ (List.mem_map.mpr ⟨it, hitCs, rfl⟩)) row hlk f hfne a hfa
      · rcases (sub.mem_allNodeAddrs_branch i).mp hiN with rfl | ⟨c, hc, hic⟩
        · have hreq : row = r0 := Option.some.inj (hlk.symm.trans hl0)
          subst hreq
          have hmemL : sub.addr ∈ t.levelAt (h + 1) :=
            hsubL (h + 1) le_rfl sub.addr (by simp [NTree.levelAt])
          have hhLeH : h + 1 ≤ H := by
            by_contra! hgt
            have := t.levelAt_gt hgt
            rw [this] at hmemL
            simp at hmemL
          obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmemL
          obtain ⟨rD, hlD, hprv, hnxt⟩ := hdllN (h + 1) hhLeH idx hidx
          rw [hget] at hlD
          have hreq2 : row = rD := Option.some.inj (hlk.symm.trans hlD)
          subst hreq2
          have hchildPtr : ∀ {j : ℕ}, optPtr (sub.children[j]?.map NTree.rootAddr) = .ptr a → a ∈ owned.keys := by
            intro j hj
            obtain ⟨c, hcEq, rfl⟩ := Option.map_eq_some_iff.mp (optPtr_ptr_mem hj)
            have hcMem : c ∈ sub.children := list_getElem?_mem hcEq
            have hcRoot : c.rootAddr ∈ c.allNodeAddrs :=
              (c.mem_allNodeAddrs_iff c.rootAddr).mpr ⟨h, le_rfl, by rw [c.levelAt_self]; simp⟩
            exact (mem_keys_iff c.rootAddr).mpr (List.mem_append_right _ (hchildN c hcMem c.rootAddr hcRoot))
          have hitemPtr : ∀ {j : ℕ}, optPtr (sub.items[j]?.map Item.addr) = .ptr a → a ∈ owned.keys := by
            intro j hj
            obtain ⟨it, hitEq, rfl⟩ := Option.map_eq_some_iff.mp (optPtr_ptr_mem hj)
            have hitMem : it ∈ sub.items := list_getElem?_mem hitEq
            exact (mem_keys_iff it.addr).mpr (List.mem_append_left _ (hsubI it.addr
              (List.mem_map.mpr ⟨it, (interleave_mem_iff _ _ (by simp [sub.hlen]) it).mpr (.inl hitMem), rfl⟩)))
          fin_cases f
          · change row prevField = .ptr a at hfa; rw [hprv] at hfa
            exact (mem_keys_iff a).mpr (List.mem_append_right _
              ((t.mem_allNodeAddrs_iff a).mpr ⟨h + 1, hhLeH, list_getElem?_mem (optPtr_ptr_mem hfa)⟩))
          · change row nextField = .ptr a at hfa; rw [hnxt] at hfa
            exact (mem_keys_iff a).mpr (List.mem_append_right _
              ((t.mem_allNodeAddrs_iff a).mpr ⟨h + 1, hhLeH, list_getElem?_mem (optPtr_ptr_mem hfa)⟩))
          · change row parentField = .ptr a at hfa; rw [hp] at hfa; cases hfa
            exact (mem_keys_iff par).mpr (List.mem_append_right _ hpar)
          · change row child0Field = .ptr a at hfa; rw [hc0] at hfa; exact hchildPtr hfa
          · change row child1Field = .ptr a at hfa; rw [hc1] at hfa; exact hchildPtr hfa
          · change row child2Field = .ptr a at hfa; rw [hc2] at hfa; exact hchildPtr hfa
          · change row child3Field = .ptr a at hfa; rw [hc3] at hfa; exact hchildPtr hfa
          · change row item0Field = .ptr a at hfa; rw [hi0] at hfa; exact hitemPtr hfa
          · change row item1Field = .ptr a at hfa; rw [hi1] at hfa; exact hitemPtr hfa
          · exact (hfne rfl).elim
        · exact ih c sub.addr hsubAddrN (hchildI c hc) (hchildN c hc) (hchildL c hc)
            (hch c hc) i (List.mem_append_right _ hic) row hlk f hfne a hfa

theorem Tree24Model.closed_ptrs {root items phi owned}
    (h : Tree24Model root items phi owned) : FingerTree24.closed_ptrs owned := by
  obtain ⟨H, t, _, rfl, _, _, hkeys, hnodes, hdllI, hdllN, _⟩ := h
  exact closed_ptrs_of_nodesStored t hkeys hnodes hdllI hdllN

private theorem leafPayloads_of_items {owned : Rows} : ∀ (items : List Item),
    (∀ it ∈ items, ∃ row, owned.lookup it.addr = some row ∧ row payloadField = it.payload) →
    leafPayloads owned (items.map Item.addr) (items.map Item.payload)
  | [], _ => trivial
  | it :: rest, h => by
      obtain ⟨row, hlk, hpay⟩ := h it List.mem_cons_self
      exact ⟨row, hlk, hpay, leafPayloads_of_items rest (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

private theorem nodesStored_item_payload {owned : Rows} : ∀ {h : ℕ} {par : ℕ} (t : NTree h),
    t.NodesStored owned par →
    ∀ it ∈ t.inOrder, ∃ row, owned.lookup it.addr = some row ∧ row payloadField = it.payload
  | 0, _, t, hst, it, hit => by
      obtain ⟨_, hits⟩ := hst
      obtain ⟨row, hlk, _, _, _, _, _, _, _, hpay⟩ := hits it hit
      exact ⟨row, hlk, hpay⟩
  | _ + 1, _, t, hst, it, hit => by
      obtain ⟨_, hits, hch⟩ := hst
      rcases (interleave_mem_iff (t.children.map NTree.inOrder) t.items (by simp [t.hlen]) it).mp hit with
        hroot | ⟨cs, hcs, hitCs⟩
      · obtain ⟨row, hlk, _, _, _, _, _, _, _, hpay⟩ := hits it hroot
        exact ⟨row, hlk, hpay⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcs
        exact nodesStored_item_payload c (hch c hc) it hitCs

/-- Every `Tree24Model` directly implies `FingerTree24.Rep` with zero adapter. -/
theorem Tree24Model.toRep {root leftEnd rightEnd : ℕ} {items : List Item} {phi : ℕ} {owned : Rows}
    (h : Tree24Model root items phi owned)
    (hL : items.head?.map Item.addr = some leftEnd)
    (hR : items.getLast?.map Item.addr = some rightEnd) :
    FingerTree24.Rep root leftEnd rightEnd (items.map Item.payload) phi owned := by
  have hcl := h.closed_ptrs
  obtain ⟨H, t, hroot, rfl, hndAll, _, _, hnodes, hdllI, hdllN, hphi⟩ := h
  have hndSplit := List.nodup_append.mp hndAll
  let sh : Shape ℕ := {
    height := H + 1
    levels := t.allLevels
    level_count := by simp [NTree.allLevels, NTree.nodeLevels]
    leaves := t.allItemAddrs
    leaf_level := rfl
    leaf_nodup := hndSplit.1
    degree := t.degreeAt
    arities := by
      intro L hLmem a ha
      have haN : a ∈ t.allNodeAddrs := List.mem_flatten.mpr ⟨L, by simpa [NTree.allLevels] using hLmem, ha⟩
      exact t.degreeAt_bounds hndSplit.2.1 a haN
  }
  refine ⟨sh, ?_, ?_, ?_, ?_, ?_, hcl, ?_⟩
  · simpa [sh, NTree.allItemAddrs, List.head?_map] using hL
  · simpa [sh, NTree.allItemAddrs, List.getLast?_map] using hR
  · change (t.allLevels.getLast?).join = some [root]
    have hlast : t.allLevels.getLast? = some [root] := by
      simp only [NTree.allLevels, NTree.nodeLevels]
      rw [List.getLast?_cons, List.range_succ, List.map_append, List.map_singleton,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp [NTree.levelAt_self, hroot]
    rw [hlast]
    rfl
  · exact leafPayloads_of_items t.inOrder (nodesStored_item_payload t hnodes)
  · intro L hLmem
    simp only [sh, NTree.allLevels, NTree.nodeLevels, List.mem_cons, List.mem_map, List.mem_range] at hLmem
    rcases hLmem with rfl | ⟨d, hd, rfl⟩
    · exact hdllI.toLevelLinks
    · exact (hdllN d (by omega)).toLevelLinks
  · rw [hphi]
    symm
    change ((t.allLevels.drop 1).flatten.map (fun a => degreeCredit (t.degreeAt a))).sum = t.credit
    simpa [NTree.allLevels, NTree.allNodeAddrs] using t.potential_eq_credit hndSplit.2.1

/-- First item of `t.inOrder` is hosted in the leftmost bottom node (`(t.levelAt 0).head?`),
and the first node of `t.levelAt d` has parent equal to the first node of `t.levelAt (d + 1)`. -/
private theorem first_item_host {owned : Rows} : ∀ {h : ℕ} {par : ℕ} (t : NTree h),
    t.NodesStored owned par →
    ∃ a1 a1s a2 a2s, t.inOrder.map Item.addr = a1 :: a1s ∧ t.levelAt 0 = a2 :: a2s ∧
      ∃ row, owned.lookup a1 = some row ∧ row parentField = .ptr a2
  | 0, _, t, hst => by
      obtain ⟨_, hits⟩ := hst
      cases hitEq : t.items with
      | nil => have := t.hlo; simp [hitEq] at this
      | cons it rest =>
          obtain ⟨row, hlk, hp, _⟩ := hits it (by simp [hitEq])
          exact ⟨it.addr, rest.map Item.addr, t.addr, [], by simp [NTree.inOrder, hitEq], rfl, row, hlk, hp⟩
  | h + 1, _, t, hst => by
      obtain ⟨_, _, hch⟩ := hst
      have hpos : 0 < t.children.length := by have := t.hlo; have := t.hlen; omega
      have hneCs : t.children ≠ [] := List.ne_nil_of_length_pos hpos
      cases hcsEq : t.children with
      | nil => exact (hneCs hcsEq).elim
      | cons c0 cs =>
          cases hitEq : t.items with
          | nil => have := t.hlo; simp [hitEq] at this
          | cons it0 its =>
              obtain ⟨a1, a1s, a2, a2s, hI0, hL0, row, hlk, hp⟩ :=
                first_item_host c0 (hch c0 (by simp [hcsEq]))
              have hInOrd : t.inOrder.map Item.addr =
                  a1 :: (a1s ++ [it0.addr] ++ (interleave (cs.map NTree.inOrder) its).map Item.addr) := by
                have hIn0 : t.inOrder = c0.inOrder ++ [it0] ++ interleave (cs.map NTree.inOrder) its := by
                  simp [NTree.inOrder, hcsEq, hitEq, interleave]
                rw [hIn0, List.map_append, List.map_append, hI0]
                simp [List.cons_append]
              have hLev0 : t.levelAt 0 = a2 :: (a2s ++ cs.flatMap (NTree.levelAt 0)) := by
                simp [NTree.levelAt, hcsEq, hL0, List.cons_append]
              exact ⟨a1, _, a2, _, hInOrd, hLev0, row, hlk, hp⟩

private theorem first_level_parent {owned : Rows} : ∀ {h : ℕ} {par : ℕ} (t : NTree h),
    t.NodesStored owned par →
    ∀ d, d < h →
      ∃ a1 a1s a2 a2s, t.levelAt d = a1 :: a1s ∧ t.levelAt (d + 1) = a2 :: a2s ∧
        ∃ row, owned.lookup a1 = some row ∧ row parentField = .ptr a2
  | 0, _, _, _, _, hd => by omega
  | h + 1, _, t, hst, d, hd => by
      obtain ⟨_, _, hch⟩ := hst
      have hpos : 0 < t.children.length := by have := t.hlo; have := t.hlen; omega
      cases hcsEq : t.children with
      | nil => simp [hcsEq] at hpos
      | cons c0 cs =>
          by_cases heq : d = h
          · subst d
            have hL1 : t.levelAt (h + 1) = [t.addr] := by simp [NTree.levelAt]
            have hL0 : t.levelAt h = c0.rootAddr :: cs.flatMap (NTree.levelAt h) := by
              simp [NTree.levelAt, hcsEq, NTree.levelAt_self]
            have hparRow : ∃ row, owned.lookup c0.rootAddr = some row ∧ row parentField = .ptr t.addr := by
              have hst0 := hch c0 (by simp [hcsEq])
              cases h with
              | zero =>
                  obtain ⟨⟨row, hlk, hp, _⟩, _⟩ := hst0
                  exact ⟨row, hlk, hp⟩
              | succ _ =>
                  obtain ⟨⟨row, hlk, hp, _⟩, _, _⟩ := hst0
                  exact ⟨row, hlk, hp⟩
            exact ⟨c0.rootAddr, _, t.addr, [], hL0, hL1, hparRow⟩
          · obtain ⟨a1, a1s, a2, a2s, hLd, hLd1, row, hlk, hp⟩ :=
              first_level_parent c0 (hch c0 (by simp [hcsEq])) d (by omega)
            have hne1 : d ≠ h + 1 := by omega
            have hne2 : d + 1 ≠ h + 1 := by omega
            refine ⟨a1, a1s ++ cs.flatMap (NTree.levelAt d), a2, a2s ++ cs.flatMap (NTree.levelAt (d + 1)),
              ?_, ?_, row, hlk, hp⟩
            · simp [NTree.levelAt, hne1, hcsEq, hLd, List.cons_append]
            · change (if d + 1 = h + 1 then [t.addr] else t.children.flatMap (NTree.levelAt (d + 1))) = _
              simp [heq, hcsEq, hLd1, List.cons_append]

/-- Every `Tree24Model` directly satisfies `FingerTree24.LevelsReclaimable` so
`FingerTree24.reclaim_framed_runs` reclaims 100% of `owned` with real hardware `.release`. -/
theorem Tree24Model.toLevelsReclaimable {root leftEnd : ℕ} {items : List Item} {phi : ℕ} {owned : Rows}
    (h : Tree24Model root items phi owned)
    (hL : items.head?.map Item.addr = some leftEnd) :
    ∃ levels rest,
      levels.head? = some (leftEnd :: rest) ∧
      owned.keys = levels.flatten.toFinset ∧
      FingerTree24.LevelsReclaimable root owned levels := by
  obtain ⟨H, t, hroot, rfl, hndAll, _, hkeys, hnodes, hdllI, hdllN, _⟩ := h
  have hflatEq : t.allLevels.flatten = t.allAddrs := by
    simp [NTree.allLevels, NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs]
  have hhead : ∃ rest, t.inOrder.map Item.addr = leftEnd :: rest := by
    cases hEq : t.inOrder with
    | nil => exact (t.inOrder_nonempty hEq).elim
    | cons a as =>
        simp [hEq] at hL
        exact ⟨as.map Item.addr, by simp [hL]⟩
  obtain ⟨rest, hrest⟩ := hhead
  refine ⟨t.allLevels, rest, by simp [NTree.allLevels, hrest], by rw [hflatEq]; exact hkeys, ?_⟩
  refine ⟨by rw [hflatEq]; exact hndAll, ?_, ?_, ?_⟩
  · intro L hLmem
    simp only [NTree.allLevels, NTree.nodeLevels, List.mem_cons, List.mem_map, List.mem_range] at hLmem
    rcases hLmem with rfl | ⟨d, hd, rfl⟩
    · exact ⟨by simp [hrest], hdllI.toSpineAt⟩
    · exact ⟨t.levelAt_nonempty (by omega), (hdllN d (by omega)).toSpineAt⟩
  · intro L1 L2 hadj a1 a1s a2 a2s h1 h2
    rcases hadj with ⟨pre, suf, hEq⟩
    have hidx1 : t.allLevels[pre.length]? = some L1 := by
      rw [hEq, List.getElem?_append_right le_rfl]; simp
    have hidx2 : t.allLevels[pre.length + 1]? = some L2 := by
      rw [hEq, List.getElem?_append_right (by omega)]
      have : pre.length + 1 - pre.length = 1 := by omega
      simp [this]
    have hneRoot : a1 ≠ root := by
      intro heq
      subst a1
      have hrootInLast : root ∈ t.levelAt H := by rw [t.levelAt_self, hroot]; simp
      have hlenAll : t.allLevels.length = H + 2 := by simp [NTree.allLevels, NTree.nodeLevels]
      have hpreLt : pre.length < H + 1 := by
        have : pre.length + 2 ≤ t.allLevels.length := by rw [hEq]; simp
        omega
      have ha1Last : root ∈ t.allLevels[H + 1]'(by omega) := by
        simpa [NTree.allLevels, NTree.nodeLevels, List.getElem_cons_succ, List.getElem_range] using hrootInLast
      have hndFlat : t.allLevels.flatten.Nodup := by rw [hflatEq]; exact hndAll
      have hpw := (List.nodup_flatten.mp hndFlat).2
      have hdisj := (List.pairwise_iff_getElem.mp hpw) pre.length (H + 1) (by omega) (by omega) hpreLt
      have ha1Pre : root ∈ t.allLevels[pre.length]'(by omega) := by
        have : t.allLevels[pre.length]'(by omega) = L1 := by
          simpa [List.getElem?_eq_getElem (show pre.length < t.allLevels.length by omega)] using hidx1
        rw [this, h1]; simp
      exact hdisj ha1Pre ha1Last
    cases hpreLen : pre.length with
    | zero =>
        have hL1 : L1 = t.inOrder.map Item.addr := by simpa [NTree.allLevels, hpreLen] using hidx1.symm
        have hL2 : L2 = t.levelAt 0 := by
          simpa [NTree.allLevels, NTree.nodeLevels, hpreLen, List.range_succ_eq_map] using hidx2.symm
        obtain ⟨b1, b1s, b2, b2s, hb1, hb2, row, hlk, hp⟩ := first_item_host t hnodes
        rw [← hL1, h1] at hb1; cases hb1
        rw [← hL2, h2] at hb2; cases hb2
        exact ⟨row, hlk, hp, hneRoot⟩
    | succ d =>
        have hdLt : d < H := by
          have : pre.length + 2 ≤ t.allLevels.length := by rw [hEq]; simp
          simp [NTree.allLevels, NTree.nodeLevels] at this; omega
        have hL1 : L1 = t.levelAt d := by
          have := hidx1
          simp only [NTree.allLevels, NTree.nodeLevels, hpreLen, List.getElem?_cons_succ,
            List.getElem?_map, List.getElem?_range (show d < H + 1 by omega), Option.map_some,
            Option.some.injEq] at this
          exact this.symm
        have hL2 : L2 = t.levelAt (d + 1) := by
          have := hidx2
          simp only [NTree.allLevels, NTree.nodeLevels, hpreLen, List.getElem?_cons_succ,
            List.getElem?_map, List.getElem?_range (show d + 1 < H + 1 by omega), Option.map_some,
            Option.some.injEq] at this
          exact this.symm
        obtain ⟨b1, b1s, b2, b2s, hb1, hb2, row, hlk, hp⟩ := first_level_parent t hnodes d hdLt
        rw [← hL1, h1] at hb1; cases hb1
        rw [← hL2, h2] at hb2; cases hb2
        exact ⟨row, hlk, hp, hneRoot⟩
  · refine ⟨[root], ?_, root, [], rfl, rfl⟩
    simp only [NTree.allLevels, NTree.nodeLevels]
    rw [List.getLast?_cons, List.range_succ, List.map_append, List.map_singleton,
      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [NTree.levelAt_self, hroot]

theorem Tree24Rep.card_le {root leftEnd rightEnd xs phi owned}
    (h : Tree24Rep root leftEnd rightEnd xs phi owned) : owned.keys.card ≤ 2 * xs.length := by
  obtain ⟨items, rfl, _, _, hm⟩ := h
  simpa using hm.card_le

theorem Tree24Rep.toRep {root leftEnd rightEnd xs phi owned}
    (h : Tree24Rep root leftEnd rightEnd xs phi owned) :
    FingerTree24.Rep root leftEnd rightEnd (xs.map Prod.snd) phi owned := by
  obtain ⟨items, rfl, hL, hR, hm⟩ := h
  have hmap : (items.map (fun it => (it.key, it.payload))).map Prod.snd = items.map Item.payload := by
    simp [List.map_map]
  rw [hmap]
  exact hm.toRep hL hR

theorem Tree24Rep.toLevelsReclaimable {root leftEnd rightEnd xs phi owned}
    (h : Tree24Rep root leftEnd rightEnd xs phi owned) :
    ∃ levels rest,
      levels.head? = some (leftEnd :: rest) ∧
      owned.keys = levels.flatten.toFinset ∧
      FingerTree24.LevelsReclaimable root owned levels := by
  obtain ⟨items, _, hL, _, hm⟩ := h
  exact hm.toLevelsReclaimable hL

/-! ### Section 3: Zipper Locators, Framing Helpers, `createSingleton`, and DLL Primitives -/

theorem rows_insert_same {F : ℕ} {h : HeapFrame.Rows F} {a : ℕ} {r1 r2 : Fin F → Word} :
    (h.insert a r1).insert a r2 = h.insert a r2 := by
  apply Finmap.ext_lookup
  intro i
  by_cases eq : i = a
  · subst eq; simp
  · simp [Finmap.lookup_insert_of_ne _ eq]

theorem agreeStruct_refl (h : Rows) (a : ℕ) : AgreeStruct h h a :=
  fun r hr => ⟨r, hr, fun _ _ => rfl⟩

theorem agreeStruct_trans {h1 h2 h3 : Rows} {a : ℕ}
    (h12 : AgreeStruct h1 h2 a) (h23 : AgreeStruct h2 h3 a) : AgreeStruct h1 h3 a := by
  intro r1 hr1
  obtain ⟨r2, hr2, hf12⟩ := h12 r1 hr1
  obtain ⟨r3, hr3, hf23⟩ := h23 r2 hr2
  exact ⟨r3, hr3, fun f hf => (hf23 f hf).trans (hf12 f hf)⟩

theorem agreeStruct_insert_ne {h : Rows} {a b : ℕ} {r : Record} (hne : b ≠ a) :
    AgreeStruct h (h.insert a r) b :=
  agreeStruct_of_lookup_eq (Finmap.lookup_insert_of_ne _ hne)

theorem agreeStruct_erase_ne {h : Rows} {a b : ℕ} (hne : b ≠ a) :
    AgreeStruct h (h.erase a) b :=
  agreeStruct_of_lookup_eq (Finmap.lookup_erase_ne hne)

theorem agreeStruct_insert_dll {h : Rows} {a : ℕ} {r : Record} {f : Fields} {w : Word}
    (hl : h.lookup a = some r) (hf : f.val < 2) (b : ℕ) :
    AgreeStruct h (h.insert a (Function.update r f w)) b := by
  by_cases eq : b = a
  · subst eq
    intro r1 hr1
    have hreq : r1 = r := Option.some.inj (hr1.symm.trans hl)
    subst r1
    refine ⟨Function.update r f w, Finmap.lookup_insert _, fun g hg => ?_⟩
    have hne : g ≠ f := fun e => by subst e; omega
    exact Function.update_of_ne hne w r
  · exact agreeStruct_insert_ne eq

theorem NPath.height_le : ∀ {h H : ℕ} (_ : NPath h H), h ≤ H
  | _, _, .top => le_rfl
  | _, _, .up _ _ _ _ _ _ _ _ _ outer => Nat.le_of_succ_le (NPath.height_le outer)

theorem NPath.NodesStored.congr {h1 h2 : Rows} : ∀ {h H : ℕ} {ctx : NPath h H} {focusAddr : ℕ},
    ctx.NodesStored h1 focusAddr →
    (∀ a, a ∈ ctx.leftInOrder.map Item.addr ∨ a ∈ ctx.rightInOrder.map Item.addr ∨
      (∃ d ≤ h, a ∈ ctx.leftLevel d ∨ a ∈ ctx.rightLevel d) ∨
      (∃ d, h < d ∧ d ≤ H ∧ a ∈ ctx.upperLevel d) → AgreeStruct h1 h2 a) →
    ctx.NodesStored h2 focusAddr
  | _, _, .top, _, _, _ => trivial
  | h, H, .up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer, focusAddr, hs, hag => by
      obtain ⟨⟨r1, hl1, hp, hc0, hc1, hc2, hc3, hi0, hi1, hi2⟩, hits, hlch, hrch, hout⟩ := hs
      have hHge : h + 1 ≤ H := outer.height_le
      have haddrMem : addr ∈ (NPath.up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer).upperLevel (h + 1) := by
        simp [NPath.upperLevel]
      obtain ⟨r2, hl2, hf⟩ := hag addr (.inr (.inr (.inr ⟨h + 1, by omega, hHge, haddrMem⟩))) r1 hl1
      have hmemInterPre : ∀ {its : List Item} {cs : List (NTree h)}, cs.length = its.length →
          ∀ it, (it ∈ its ∨ ∃ c ∈ cs, it ∈ c.inOrder) → it ∈ interleavePrefix (cs.map NTree.inOrder) its := by
        intro its cs
        induction cs generalizing its with
        | nil =>
            intro hl it h; cases its with | nil => simp at h | cons _ _ => simp at hl
        | cons c cs ih =>
            intro hl it h
            cases its with
            | nil => simp at hl
            | cons x xs =>
                simp only [List.map_cons, interleavePrefix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                rcases h with hxs | ⟨d, hd, hitd⟩
                · rcases List.mem_cons.mp hxs with rfl | hxs'
                  · exact .inl (.inr rfl)
                  · exact .inr (ih (by simpa using hl) it (.inl hxs'))
                · rcases List.mem_cons.mp hd with rfl | hd'
                  · exact .inl (.inl hitd)
                  · exact .inr (ih (by simpa using hl) it (.inr ⟨d, hd', hitd⟩))
      have hmemInterSuf : ∀ {its : List Item} {cs : List (NTree h)}, cs.length = its.length →
          ∀ it, (it ∈ its ∨ ∃ c ∈ cs, it ∈ c.inOrder) → it ∈ interleaveSuffix its (cs.map NTree.inOrder) := by
        intro its cs
        induction cs generalizing its with
        | nil =>
            intro hl it h; cases its with | nil => simp at h | cons _ _ => simp at hl
        | cons c cs ih =>
            intro hl it h
            cases its with
            | nil => simp at hl
            | cons x xs =>
                simp only [List.map_cons, interleaveSuffix, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
                rcases h with hxs | ⟨d, hd, hitd⟩
                · rcases List.mem_cons.mp hxs with rfl | hxs'
                  · exact .inl (.inl rfl)
                  · exact .inr (ih (by simpa using hl) it (.inl hxs'))
                · rcases List.mem_cons.mp hd with rfl | hd'
                  · exact .inl (.inr hitd)
                  · exact .inr (ih (by simpa using hl) it (.inr ⟨d, hd', hitd⟩))
      refine ⟨⟨r2, hl2,
        (hf parentField (by decide)).trans hp,
        (hf child0Field (by decide)).trans hc0,
        (hf child1Field (by decide)).trans hc1,
        (hf child2Field (by decide)).trans hc2,
        (hf child3Field (by decide)).trans hc3,
        (hf item0Field (by decide)).trans hi0,
        (hf item1Field (by decide)).trans hi1,
        (hf item2Field (by decide)).trans hi2⟩, ?_, ?_, ?_, ?_⟩
      · intro it hit
        apply (hits it hit).congr
        apply hag it.addr
        rcases List.mem_append.mp hit with hl | hr
        · left
          simp only [NPath.leftInOrder, List.map_append, List.mem_append]
          right; exact List.mem_map.mpr ⟨it, hmemInterPre hlenL it (.inl hl), rfl⟩
        · right; left
          simp only [NPath.rightInOrder, List.map_append, List.mem_append]
          left; exact List.mem_map.mpr ⟨it, hmemInterSuf hlenR it (.inl hr), rfl⟩
      · intro c hc
        apply (hlch c hc).congr
        intro a ha
        apply hag a
        rcases List.mem_append.mp ha with hai | han
        · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hai
          left
          simp only [NPath.leftInOrder, List.map_append, List.mem_append]
          right; exact List.mem_map.mpr ⟨it, hmemInterPre hlenL it (.inr ⟨c, hc, hit⟩), rfl⟩
        · obtain ⟨d, hd, had⟩ := (c.mem_allNodeAddrs_iff a).mp han
          right; right; left
          exact ⟨d, hd, .inl (by simp only [NPath.leftLevel, List.mem_append, List.mem_flatMap]; exact .inr ⟨c, hc, had⟩)⟩
      · intro c hc
        apply (hrch c hc).congr
        intro a ha
        apply hag a
        rcases List.mem_append.mp ha with hai | han
        · obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hai
          right; left
          simp only [NPath.rightInOrder, List.map_append, List.mem_append]
          left; exact List.mem_map.mpr ⟨it, hmemInterSuf hlenR it (.inr ⟨c, hc, hit⟩), rfl⟩
        · obtain ⟨d, hd, had⟩ := (c.mem_allNodeAddrs_iff a).mp han
          right; right; left
          exact ⟨d, hd, .inr (by simp only [NPath.rightLevel, List.mem_append, List.mem_flatMap]; exact .inl ⟨c, hc, had⟩)⟩
      · apply NPath.NodesStored.congr hout
        intro a ha
        apply hag a
        rcases ha with hli | hri | ⟨d, hd, hdl | hdr⟩ | ⟨d, hgt, hle, hdu⟩
        · left; simp only [NPath.leftInOrder, List.map_append, List.mem_append]; exact .inl hli
        · right; left; simp only [NPath.rightInOrder, List.map_append, List.mem_append]; exact .inr hri
        · by_cases heq : d = h + 1
          · subst d
            right; right; right
            refine ⟨h + 1, by omega, hHge, ?_⟩
            simp only [NPath.upperLevel, ↓reduceIte, List.mem_append]; exact .inl (.inl hdl)
          · right; right; left
            exact ⟨d, by omega, .inl (by simp only [NPath.leftLevel, List.mem_append]; exact .inl hdl)⟩
        · by_cases heq : d = h + 1
          · subst d
            right; right; right
            refine ⟨h + 1, by omega, hHge, ?_⟩
            simp only [NPath.upperLevel, ↓reduceIte, List.mem_append]; exact .inr hdr
          · right; right; left
            exact ⟨d, by omega, .inr (by simp only [NPath.rightLevel, List.mem_append]; exact .inr hdr)⟩
        · right; right; right
          have hne : d ≠ h + 1 := by omega
          exact ⟨d, by omega, hle, by simp [NPath.upperLevel, hne, hdu]⟩

/-- Membership in `ctx` outside the focus hole implies membership in `(ctx.plug focus).allAddrs`
and non-membership in `focus.allAddrs` when `(ctx.plug focus).allAddrs.Nodup`. -/
theorem NPath.ctx_disjoint_focus {h H : ℕ} (ctx : NPath h H) (focus : NTree h)
    (hnd : (ctx.plug focus).allAddrs.Nodup) :
    ∀ a, (a ∈ ctx.leftInOrder.map Item.addr ∨ a ∈ ctx.rightInOrder.map Item.addr ∨
      (∃ d ≤ h, a ∈ ctx.leftLevel d ∨ a ∈ ctx.rightLevel d) ∨
      (∃ d, h < d ∧ d ≤ H ∧ a ∈ ctx.upperLevel d)) →
    a ∉ focus.allAddrs := by
  have hndSplit := List.nodup_append.mp hnd
  have hndI : (ctx.plug focus).allItemAddrs.Nodup := hndSplit.1
  have hndN : (ctx.plug focus).allNodeAddrs.Nodup := hndSplit.2.1
  have hdisjIN : ∀ x ∈ (ctx.plug focus).allItemAddrs, x ∉ (ctx.plug focus).allNodeAddrs :=
    fun x hx hm => hndSplit.2.2 x hx x hm rfl
  have hndLev : ∀ d ≤ H, ((ctx.plug focus).levelAt d).Nodup := by
    intro d hd
    have hfl := (List.nodup_flatten.mp hndN).1
    exact hfl ((ctx.plug focus).levelAt d) (List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩)
  have hdisjLev : ∀ d1 ≤ H, ∀ d2 ≤ H, d1 ≠ d2 →
      ∀ x ∈ (ctx.plug focus).levelAt d1, x ∉ (ctx.plug focus).levelAt d2 := by
    intro d1 hd1 d2 hd2 hne x hx1 hx2
    have hpw : ((List.range (H + 1)).map (fun d => (ctx.plug focus).levelAt d)).Pairwise List.Disjoint :=
      (List.nodup_flatten.mp hndN).2
    rw [List.pairwise_map] at hpw
    have hr := List.pairwise_iff_getElem.mp hpw
    by_cases hlt : d1 < d2
    · have hg := hr d1 d2 (by simpa using (show d1 < H + 1 by omega))
        (by simpa using (show d2 < H + 1 by omega)) hlt
      simp only [List.getElem_range] at hg
      exact hg hx1 hx2
    · have hg := hr d2 d1 (by simpa using (show d2 < H + 1 by omega))
        (by simpa using (show d1 < H + 1 by omega)) (by omega)
      simp only [List.getElem_range] at hg
      exact hg hx2 hx1
  have hHge := ctx.height_le
  intro a ha hfa
  have hPlugI : (ctx.plug focus).allItemAddrs =
      ctx.leftInOrder.map Item.addr ++ focus.allItemAddrs ++ ctx.rightInOrder.map Item.addr := by
    simp [NTree.allItemAddrs, ctx.plug_inOrder]
  rcases ha with hli | hri | ⟨d, hd, hdl | hdr⟩ | ⟨d, hgt, hle, hdu⟩
  · have hInAll : a ∈ (ctx.plug focus).allItemAddrs := by rw [hPlugI]; simp [hli]
    rcases List.mem_append.mp hfa with hfi | hfn
    · rw [hPlugI] at hndI
      have h1 := List.nodup_append.mp hndI
      have h2 := List.nodup_append.mp h1.1
      exact h2.2.2 a hli a hfi rfl
    · obtain ⟨d, hd, had⟩ := (focus.mem_allNodeAddrs_iff a).mp hfn
      have hInN : a ∈ (ctx.plug focus).allNodeAddrs :=
        ((ctx.plug focus).mem_allNodeAddrs_iff a).mpr ⟨d, by omega, by rw [ctx.plug_levelAt_le focus hd]; simp [had]⟩
      exact hdisjIN a hInAll hInN
  · have hInAll : a ∈ (ctx.plug focus).allItemAddrs := by rw [hPlugI]; simp [hri]
    rcases List.mem_append.mp hfa with hfi | hfn
    · rw [hPlugI] at hndI
      have h1 := List.nodup_append.mp hndI
      exact h1.2.2 a (List.mem_append_right _ hfi) a hri rfl
    · obtain ⟨d, hd, had⟩ := (focus.mem_allNodeAddrs_iff a).mp hfn
      have hInN : a ∈ (ctx.plug focus).allNodeAddrs :=
        ((ctx.plug focus).mem_allNodeAddrs_iff a).mpr ⟨d, by omega, by rw [ctx.plug_levelAt_le focus hd]; simp [had]⟩
      exact hdisjIN a hInAll hInN
  · have hInN : a ∈ (ctx.plug focus).allNodeAddrs :=
      ((ctx.plug focus).mem_allNodeAddrs_iff a).mpr ⟨d, by omega, by rw [ctx.plug_levelAt_le focus hd]; simp [hdl]⟩
    rcases List.mem_append.mp hfa with hfi | hfn
    · exact hdisjIN a (by rw [hPlugI]; simp [hfi]) hInN
    · obtain ⟨d2, hd2, had2⟩ := (focus.mem_allNodeAddrs_iff a).mp hfn
      by_cases heq : d = d2
      · subst heq
        have hndD := hndLev d (by omega)
        rw [ctx.plug_levelAt_le focus hd] at hndD
        have h1 := List.nodup_append.mp hndD
        have h2 := List.nodup_append.mp h1.1
        exact h2.2.2 a hdl a had2 rfl
      · exact hdisjLev d (by omega) d2 (by omega) heq a
          (by rw [ctx.plug_levelAt_le focus hd]; simp [hdl])
          (by rw [ctx.plug_levelAt_le focus hd2]; simp [had2])
  · have hInN : a ∈ (ctx.plug focus).allNodeAddrs :=
      ((ctx.plug focus).mem_allNodeAddrs_iff a).mpr ⟨d, by omega, by rw [ctx.plug_levelAt_le focus hd]; simp [hdr]⟩
    rcases List.mem_append.mp hfa with hfi | hfn
    · exact hdisjIN a (by rw [hPlugI]; simp [hfi]) hInN
    · obtain ⟨d2, hd2, had2⟩ := (focus.mem_allNodeAddrs_iff a).mp hfn
      by_cases heq : d = d2
      · subst heq
        have hndD := hndLev d (by omega)
        rw [ctx.plug_levelAt_le focus hd] at hndD
        have h1 := List.nodup_append.mp hndD
        exact h1.2.2 a (List.mem_append_right _ had2) a hdr rfl
      · exact hdisjLev d (by omega) d2 (by omega) heq a
          (by rw [ctx.plug_levelAt_le focus hd]; simp [hdr])
          (by rw [ctx.plug_levelAt_le focus hd2]; simp [had2])
  · have hInD : a ∈ (ctx.plug focus).levelAt d := by rw [ctx.plug_levelAt_gt focus hgt]; exact hdu
    have hInN : a ∈ (ctx.plug focus).allNodeAddrs :=
      ((ctx.plug focus).mem_allNodeAddrs_iff a).mpr ⟨d, hle, hInD⟩
    rcases List.mem_append.mp hfa with hfi | hfn
    · exact hdisjIN a (by rw [hPlugI]; simp [hfi]) hInN
    · obtain ⟨d2, hd2, had2⟩ := (focus.mem_allNodeAddrs_iff a).mp hfn
      exact hdisjLev d hle d2 (by omega) (by omega) a hInD
        (by rw [ctx.plug_levelAt_le focus hd2]; simp [had2])

/-! #### Zipper Decompositions: `locateLeftmost`, `locateRightmost`, `locateItem` -/

def NPath.comp : {a b c : ℕ} → NPath a b → NPath b c → NPath a c
  | _, _, _, .top, q => q
  | _, _, _, .up addr lIts rIts lCs rCs hl hr hlo hhi outer, q =>
      .up addr lIts rIts lCs rCs hl hr hlo hhi (outer.comp q)

theorem NPath.comp_plug : ∀ {a b c : ℕ} (p : NPath a b) (q : NPath b c) (f : NTree a),
    (p.comp q).plug f = q.plug (p.plug f)
  | _, _, _, .top, _, _ => rfl
  | _, _, _, .up _ _ _ _ _ _ _ _ _ outer, q, _ => NPath.comp_plug outer q _

def NTree.locateLeftmost : ∀ {H : ℕ} (t : NTree H),
    { p : NPath 0 H × NTree 0 // p.1.plug p.2 = t ∧ p.1.leftInOrder = [] ∧
      ∀ d ≤ H, p.1.leftLevel d = [] }
  | 0, t => ⟨(.top, t), rfl, rfl, fun _ _ => rfl⟩
  | H + 1, t =>
      match hc : t.children, hi : t.items with
      | c0 :: cs, it0 :: its =>
          let r := NTree.locateLeftmost c0
          let topStep : NPath H (H + 1) :=
            .up t.addr [] (it0 :: its) [] cs rfl (by have := t.hlen; simp [hc, hi] at this; omega)
              (by simp) (by have := t.hhi; simp [hi] at this; simp; omega) .top
          ⟨(r.val.1.comp topStep, r.val.2), by
            refine ⟨?_, ?_, ?_⟩
            · rw [NPath.comp_plug, r.property.1]
              change (⟨t.addr, [] ++ it0 :: its, [] ++ [c0] ++ cs, _, _, _⟩ : BranchNode _) = t
              cases t
              simp only [List.nil_append, List.cons_append, BranchNode.mk.injEq] at hc hi ⊢
              exact ⟨trivial, hi.symm, hc.symm⟩
            · suffices ∀ {a b : ℕ} (p : NPath a b) (q : NPath b (H + 1)),
                  p.leftInOrder = [] → q.leftInOrder = [] → (p.comp q).leftInOrder = [] by
                exact this r.val.1 topStep r.property.2.1 (by simp [topStep, NPath.leftInOrder, interleavePrefix])
              intro a b p q hp hq
              induction p with
              | top => exact hq
              | up _ lI _ lC _ _ _ _ _ out ih =>
                  simp only [NPath.leftInOrder, List.append_eq_nil_iff] at hp
                  simp only [NPath.comp, NPath.leftInOrder, ih q hp.1 hq, hp.2, List.append_nil]
            · intro d hd
              suffices ∀ {a b : ℕ} (p : NPath a b) (q : NPath b (H + 1)),
                  p.leftLevel d = [] → q.leftLevel d = [] → (p.comp q).leftLevel d = [] by
                by_cases hle : d ≤ H
                · exact this r.val.1 topStep (r.property.2.2 d hle) (by simp [topStep, NPath.leftLevel])
                · have hgt : H < d := by omega
                  have hlt0 : r.val.1.leftLevel d = [] := by
                    have haux : ∀ {a b : ℕ} (p : NPath a b), b < d → p.leftLevel d = [] := by
                      intro a b p hbd
                      induction p with
                      | top => rfl
                      | up _ _ _ lC _ _ _ _ _ out ih =>
                          simp only [NPath.leftLevel, ih hbd, List.nil_append, List.flatMap_eq_nil_iff]
                          intro c _; exact NTree.levelAt_gt c (by have := out.height_le; omega)
                    exact haux r.val.1 hgt
                  exact this r.val.1 topStep hlt0 (by simp [topStep, NPath.leftLevel])
              intro a b p q hp hq
              induction p with
              | top => exact hq
              | up _ _ _ lC _ _ _ _ _ out ih =>
                  simp only [NPath.leftLevel, List.append_eq_nil_iff] at hp
                  simp only [NPath.comp, NPath.leftLevel, ih q hp.1 hq, hp.2, List.append_nil]⟩
      | [], _ => absurd (show 0 < t.children.length by have := t.hlo; have := t.hlen; omega) (by simp [hc])
      | _ :: _, [] => absurd t.hlo (by simp [hi])

def NTree.locateRightmost : ∀ {H : ℕ} (t : NTree H),
    { p : NPath 0 H × NTree 0 // p.1.plug p.2 = t ∧ p.1.rightInOrder = [] ∧
      ∀ d ≤ H, p.1.rightLevel d = [] }
  | 0, t => ⟨(.top, t), rfl, rfl, fun _ _ => rfl⟩
  | H + 1, t =>
      have hneCs : t.children ≠ [] := by
        intro h; have := t.hlo; have := t.hlen; rw [h] at this; simp at this
      let lCs := t.children.dropLast
      let cLast := t.children.getLast hneCs
      have hcsEq : t.children = lCs ++ [cLast] := (List.dropLast_append_getLast hneCs).symm
      let r := NTree.locateRightmost cLast
      let topStep : NPath H (H + 1) :=
        .up t.addr t.items [] lCs [] (by have := t.hlen; rw [hcsEq] at this; simp at this; omega)
          rfl (by simpa using t.hlo) (by simpa using t.hhi) .top
      ⟨(r.val.1.comp topStep, r.val.2), by
        refine ⟨?_, ?_, ?_⟩
        · rw [NPath.comp_plug, r.property.1]
          change (⟨t.addr, t.items ++ [], lCs ++ [cLast] ++ [], _, _, _⟩ : BranchNode _) = t
          cases t
          simp only [List.append_nil, BranchNode.mk.injEq] at hcsEq ⊢
          exact ⟨trivial, trivial, hcsEq.symm⟩
        · suffices ∀ {a b : ℕ} (p : NPath a b) (q : NPath b (H + 1)),
              p.rightInOrder = [] → q.rightInOrder = [] → (p.comp q).rightInOrder = [] by
            exact this r.val.1 topStep r.property.2.1 (by simp [topStep, NPath.rightInOrder, interleaveSuffix])
          intro a b p q hp hq
          induction p with
          | top => exact hq
          | up _ _ rI _ rC _ _ _ _ out ih =>
              simp only [NPath.rightInOrder, List.append_eq_nil_iff] at hp
              simp only [NPath.comp, NPath.rightInOrder, ih q hp.2 hq, hp.1, List.append_nil]
        · intro d hd
          suffices ∀ {a b : ℕ} (p : NPath a b) (q : NPath b (H + 1)),
              p.rightLevel d = [] → q.rightLevel d = [] → (p.comp q).rightLevel d = [] by
            by_cases hle : d ≤ H
            · exact this r.val.1 topStep (r.property.2.2 d hle) (by simp [topStep, NPath.rightLevel])
            · have hgt : H < d := by omega
              have hrt0 : r.val.1.rightLevel d = [] := by
                have haux : ∀ {a b : ℕ} (p : NPath a b), b < d → p.rightLevel d = [] := by
                  intro a b p hbd
                  induction p with
                  | top => rfl
                  | up _ _ _ _ rC _ _ _ _ out ih =>
                      simp only [NPath.rightLevel, ih hbd, List.append_nil, List.flatMap_eq_nil_iff]
                      intro c _; exact NTree.levelAt_gt c (by have := out.height_le; omega)
                exact haux r.val.1 hgt
              exact this r.val.1 topStep hrt0 (by simp [topStep, NPath.rightLevel])
          intro a b p q hp hq
          induction p with
          | top => exact hq
          | up _ _ _ _ rC _ _ _ _ out ih =>
              simp only [NPath.rightLevel, List.append_eq_nil_iff] at hp
              simp only [NPath.comp, NPath.rightLevel, ih q hp.2 hq, hp.1, List.append_nil]⟩

/-- Result of locating an item `it ∈ t.inOrder`: either inside a bottom node (`h = 0`),
or inside an internal node (`h = d + 1`) flanked by children `cL, cR`. -/
inductive ItemLoc (H : ℕ) (t : NTree H) (it : Item) : Type where
  | bottom (ctx : NPath 0 H) (leaf : NTree 0) (lIts rIts : List Item)
      (hplug : ctx.plug leaf = t) (hleaf : leaf.items = lIts ++ [it] ++ rIts)
  | internal {d : ℕ} (ctx : NPath (d + 1) H) (nd : NTree (d + 1))
      (lIts rIts : List Item) (lCs : List (NTree d)) (cL cR : NTree d) (rCs : List (NTree d))
      (hplug : ctx.plug nd = t)
      (hits : nd.items = lIts ++ [it] ++ rIts)
      (hcs : nd.children = lCs ++ [cL, cR] ++ rCs)
      (hl : lCs.length = lIts.length) (hr : rCs.length = rIts.length)

def NTree.locateItem : ∀ {H : ℕ} (t : NTree H) (it : Item), it ∈ t.inOrder → ItemLoc H t it
  | 0, t, it, hit =>
      have hidx : ∃ i : ℕ, ∃ hi : i < t.items.length, t.items[i] = it := List.getElem_of_mem hit
      let i := Classical.choose hidx
      have hi : i < t.items.length := (Classical.choose_spec hidx).1
      have hget : t.items[i] = it := (Classical.choose_spec hidx).2
      .bottom .top t (t.items.take i) (t.items.drop (i + 1)) rfl (by
        have hdrop : t.items.drop i = it :: t.items.drop (i + 1) := by
          rw [← hget]; exact List.drop_eq_getElem_cons hi
        simpa [List.append_assoc] using (List.take_append_drop i t.items).symm.trans (by rw [hdrop]))
  | H + 1, t, it, hit =>
      if hroot : it ∈ t.items then
        have hidx : ∃ i : ℕ, ∃ hi : i < t.items.length, t.items[i] = it := List.getElem_of_mem hroot
        let i := Classical.choose hidx
        have hi : i < t.items.length := (Classical.choose_spec hidx).1
        have hget : t.items[i] = it := (Classical.choose_spec hidx).2
        have hci : i < t.children.length := by have := t.hlen; omega
        have hci1 : i + 1 < t.children.length := by have := t.hlen; omega
        .internal .top t (t.items.take i) (t.items.drop (i + 1))
          (t.children.take i) t.children[i] t.children[i + 1] (t.children.drop (i + 2))
          rfl
          (by
            have hdrop : t.items.drop i = it :: t.items.drop (i + 1) := by
              rw [← hget]; exact List.drop_eq_getElem_cons hi
            simpa [List.append_assoc] using (List.take_append_drop i t.items).symm.trans (by rw [hdrop]))
          (by simp [List.append_assoc])
          (by simp; omega)
          (by have := t.hlen; simp; omega)
      else
        have hch : ∃ j : ℕ, ∃ hj : j < t.children.length, it ∈ t.children[j].inOrder := by
          rcases (interleave_mem_iff (t.children.map NTree.inOrder) t.items (by simp [t.hlen]) it).mp hit with
            hr | ⟨cs, hcs, hitc⟩
          · exact (hroot hr).elim
          · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hcs
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
            exact ⟨j, hj, hitc⟩
        let j := Classical.choose hch
        have hj : j < t.children.length := (Classical.choose_spec hch).1
        have hitj : it ∈ t.children[j].inOrder := (Classical.choose_spec hch).2
        let topStep : NPath H (H + 1) :=
          .up t.addr (t.items.take j) (t.items.drop j)
            (t.children.take j) (t.children.drop (j + 1))
            (by have := t.hlen; simp; omega)
            (by have := t.hlen; simp; omega)
            (by have := t.hlo; simp; omega)
            (by have := t.hhi; simp; omega)
            .top
        let cj : NTree H := t.children[j]
        have htopPlug : topStep.plug cj = t := by
          have hI : t.items.take j ++ t.items.drop j = t.items := List.take_append_drop j t.items
          have hC : t.children.take j ++ [cj] ++ t.children.drop (j + 1) = t.children := by
            simp [cj]
          change (⟨t.addr, t.items.take j ++ t.items.drop j,
            t.children.take j ++ [cj] ++ t.children.drop (j + 1), _, _, _⟩ : BranchNode _) = t
          cases t
          simp only [BranchNode.mk.injEq] at hI hC ⊢
          exact ⟨trivial, hI, hC⟩
        match NTree.locateItem cj it hitj with
        | .bottom ctx leaf lIts rIts hplug hleaf =>
            .bottom (ctx.comp topStep) leaf lIts rIts
              (by rw [NPath.comp_plug, hplug, htopPlug]) hleaf
        | .internal ctx nd lIts rIts lCs cL cR rCs hplug hits hcs hl hr =>
            .internal (ctx.comp topStep) nd lIts rIts lCs cL cR rCs
              (by rw [NPath.comp_plug, hplug, htopPlug]) hits hcs hl hr

/-! #### Clean `Step.exec` chaining lemmas -/

theorem Step.exec_skip {R F : ℕ} (s : Store R F) : (Step.skip : Step R F).exec s = some s := rfl

theorem Step.exec_clear {R F : ℕ} (d : Fin R) (s : Store R F) :
    (Step.clear (F := F) d).exec s = some (s.put d .nil) := rfl

theorem Step.exec_copy {R F : ℕ} (x d : Fin R) (s : Store R F) :
    (Step.copy (F := F) x d).exec s = some (s.put d (s.reg x)) := rfl

theorem Step.exec_const {R F : ℕ} (v : ℝ) (d : Fin R) (s : Store R F) :
    (Step.const (F := F) v d).exec s = some (s.put d (.scalar v)) := rfl

theorem Step.exec_read {R F : ℕ} (b : Fin R) (f : Fin F) (d : Fin R) {s : Store R F}
    {a : ℕ} {row : Fin F → Word} (hp : s.reg b = .ptr a) (hl : s.heap.lookup a = some row) :
    (Step.read b f d).exec s = some (s.put d (row f)) := by
  simp [Step.exec, hp, hl]

theorem Step.exec_write {R F : ℕ} (b : Fin R) (f : Fin F) (v : Fin R) {s : Store R F}
    {a : ℕ} {row : Fin F → Word} (hp : s.reg b = .ptr a) (hl : s.heap.lookup a = some row) :
    (Step.write b f v).exec s =
      some { s with heap := s.heap.insert a (Function.update row f (s.reg v)) } := by
  simp [Step.exec, hp, hl]

theorem Step.exec_alloc {R F : ℕ} (d : Fin R) (s : Store R F) :
    (Step.alloc (F := F) d).exec s =
      some ⟨Function.update s.reg d (.ptr (s.heap.keys.sup Nat.succ)),
        s.heap.insert (s.heap.keys.sup Nat.succ) (fun _ => .nil)⟩ := rfl

theorem Step.exec_free {R F : ℕ} (p : Fin R) {s : Store R F} {a : ℕ}
    (hp : s.reg p = .ptr a) (hm : a ∈ s.heap) :
    (Step.free (F := F) p).exec s = some { s with heap := s.heap.erase a } := by
  simp [Step.exec, hp, hm]

theorem Step.exec_seq {R F : ℕ} {a b : Step R F} {s u t : Store R F}
    (ha : a.exec s = some u) (hb : b.exec u = some t) :
    (Step.seq a b).exec s = some t := by
  simp [Step.exec, ha, hb]

theorem Step.exec_ifEq_true {R F : ℕ} {x y : Fin R} {a b : Step R F} {s t : Store R F}
    (hxy : s.reg x = s.reg y) (ha : a.exec s = some t) :
    (Step.ifEq x y a b).exec s = some t := by
  simp [Step.exec, hxy, ha]

theorem Step.exec_ifEq_false {R F : ℕ} {x y : Fin R} {a b : Step R F} {s t : Store R F}
    (hxy : s.reg x ≠ s.reg y) (hb : b.exec s = some t) :
    (Step.ifEq x y a b).exec s = some t := by
  simp [Step.exec, hxy, hb]

theorem Step.exec_ifLt_true {R F : ℕ} {x y : Fin R} {a b : Step R F} {s t : Store R F}
    {vx vy : ℝ} (hx : s.reg x = .scalar vx) (hy : s.reg y = .scalar vy)
    (hlt : vx < vy) (ha : a.exec s = some t) :
    (Step.ifLt x y a b).exec s = some t := by
  simp [Step.exec, hx, hy, hlt, ha]

theorem Step.exec_ifLt_false {R F : ℕ} {x y : Fin R} {a b : Step R F} {s t : Store R F}
    {vx vy : ℝ} (hx : s.reg x = .scalar vx) (hy : s.reg y = .scalar vy)
    (hnlt : ¬ vx < vy) (hb : b.exec s = some t) :
    (Step.ifLt x y a b).exec s = some t := by
  simp [Step.exec, hx, hy, hnlt, hb]

theorem lookup_union_owned {owned frame : Rows} {a : ℕ} {r : Record}
    (h : owned.lookup a = some r) : (owned ∪ frame).lookup a = some r := by
  rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some h)]; exact h

/-! #### `createSingletonRoutine` (1-item `(2,4)`-tree) -/

def createSingletonStep : Step R 10 :=
  Step.seqList [
    .clear rNull,
    .alloc rItem,
    .alloc rRoot,
    .write rItem prevField rItem,
    .write rItem nextField rNull,
    .write rItem parentField rRoot,
    .write rItem lowField rKey,
    .write rItem highField rKey,
    .write rItem payloadField rPay,
    .write rRoot prevField rRoot,
    .write rRoot nextField rNull,
    .write rRoot parentField rRoot,
    .write rRoot item0Field rItem
  ]

def createSingletonRoutine : Prog24 := createSingletonStep.toRoutine rGuard

theorem createSingletonRoutine_runs (s : Store24) (frame : Rows) (k : ℝ) (pay : Word)
    (hheap : s.heap = frame) (hk : s.reg rKey = .scalar k) (hp : s.reg rPay = pay) :
    ∃ t owned rootA itemA,
      createSingletonRoutine.Runs s t createSingletonStep.cost (s.size + 2) ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧
      t.reg rRoot = .ptr rootA ∧ t.reg rItem = .ptr itemA ∧
      Tree24Model rootA [⟨itemA, k, pay⟩] 1 owned ∧
      Tree24Rep rootA itemA itemA [(k, pay)] 1 owned := by
  let itemA := frame.keys.sup Nat.succ
  have hitemFresh : itemA ∉ frame := fresh_notMem_heap frame
  let h1 : Rows := frame.insert itemA (fun _ => .nil)
  let rootA := h1.keys.sup Nat.succ
  have hrootFresh1 : rootA ∉ h1 := fresh_notMem_heap h1
  have hrootNeItem : rootA ≠ itemA := fun eq => hrootFresh1 (Finmap.mem_insert.mpr (.inl eq))
  have hneIR : itemA ≠ rootA := hrootNeItem.symm
  have hrootFresh : rootA ∉ frame := fun hm => hrootFresh1 (Finmap.mem_insert.mpr (.inr hm))
  let itemR0 : Record := fun _ => .nil
  let itemR1 : Record := Function.update itemR0 prevField (.ptr itemA)
  let itemR2 : Record := Function.update itemR1 nextField .nil
  let itemR3 : Record := Function.update itemR2 parentField (.ptr rootA)
  let itemR4 : Record := Function.update itemR3 lowField (.scalar k)
  let itemR5 : Record := Function.update itemR4 highField (.scalar k)
  let itemR  : Record := Function.update itemR5 payloadField pay
  let rootR0 : Record := fun _ => .nil
  let rootR1 : Record := Function.update rootR0 prevField (.ptr rootA)
  let rootR2 : Record := Function.update rootR1 nextField .nil
  let rootR3 : Record := Function.update rootR2 parentField (.ptr rootA)
  let rootR  : Record := Function.update rootR3 item0Field (.ptr itemA)
  let regF := Function.update (Function.update (Function.update s.reg rNull .nil)
    rItem (.ptr itemA)) rRoot (.ptr rootA)
  let owned : Rows := ((∅ : Rows).insert itemA itemR).insert rootA rootR
  let t : Store24 := ⟨regF, owned ∪ frame⟩
  have hdisj : owned.Disjoint frame :=
    rows_disjoint_insert_left (rows_disjoint_insert_left (fun _ h _ => Finmap.notMem_empty h) hitemFresh) hrootFresh
  have hregK : regF rKey = .scalar k := by
    simp [regF, Function.update_of_ne (by decide : rKey ≠ rRoot),
      Function.update_of_ne (by decide : rKey ≠ rItem),
      Function.update_of_ne (by decide : rKey ≠ rNull), hk]
  have hregP : regF rPay = pay := by
    simp [regF, Function.update_of_ne (by decide : rPay ≠ rRoot),
      Function.update_of_ne (by decide : rPay ≠ rItem),
      Function.update_of_ne (by decide : rPay ≠ rNull), hp]
  have hregN : regF rNull = .nil := by
    simp [regF, Function.update_of_ne (by decide : rNull ≠ rRoot),
      Function.update_of_ne (by decide : rNull ≠ rItem)]
  have hregI : regF rItem = .ptr itemA := by
    simp [regF, Function.update_of_ne (by decide : rItem ≠ rRoot)]
  have hregR : regF rRoot = .ptr rootA := by simp [regF]
  let h2 : Rows := h1.insert rootA rootR0
  have hlkI2 : h2.lookup itemA = some itemR0 := by
    rw [Finmap.lookup_insert_of_ne _ hneIR]; exact Finmap.lookup_insert _
  have hlkR_afterI : (h2.insert itemA itemR).lookup rootA = some rootR0 := by
    rw [Finmap.lookup_insert_of_ne _ hrootNeItem]; exact Finmap.lookup_insert _
  have hheapF : (h2.insert itemA itemR).insert rootA rootR = owned ∪ frame := by
    apply Finmap.ext_lookup
    intro i
    by_cases hr : i = rootA
    · subst hr
      rw [Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hr]
      by_cases hi : i = itemA
      · subst hi
        rw [Finmap.lookup_insert,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
          Finmap.lookup_insert_of_ne _ hr, Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hi, Finmap.lookup_insert_of_ne _ hr]
        have hnotO : i ∉ owned := by
          intro hm
          rcases Finmap.mem_insert.mp hm with rfl | hm2
          · exact hr rfl
          · rcases Finmap.mem_insert.mp hm2 with rfl | hm3
            · exact hi rfl
            · exact Finmap.notMem_empty hm3
        rw [Finmap.lookup_union_right hnotO]
        exact Finmap.lookup_insert_of_ne _ hi
  have hexec : createSingletonStep.exec s = some t := by
    refine Step.exec_seq (Step.exec_clear rNull s) ?_
    refine Step.exec_seq (by
      simpa [Store.put, hheap, itemA, h1] using Step.exec_alloc rItem (s.put rNull .nil)) ?_
    refine Step.exec_seq (by
      simpa [Store.put, rootA, regF, h2, rootR0] using
        Step.exec_alloc rRoot ⟨Function.update (s.put rNull .nil).reg rItem (.ptr itemA), h1⟩) ?_
    refine Step.exec_seq (by
      simpa [hregI, itemR1] using
        Step.exec_write rItem prevField rItem (s := ⟨regF, h2⟩) hregI hlkI2) ?_
    refine Step.exec_seq (by
      simpa [hregN, itemR2, rows_insert_same] using
        Step.exec_write rItem nextField rNull (s := ⟨regF, h2.insert itemA itemR1⟩) hregI (Finmap.lookup_insert _)) ?_
    refine Step.exec_seq (by
      simpa [hregR, itemR3, rows_insert_same] using
        Step.exec_write rItem parentField rRoot (s := ⟨regF, h2.insert itemA itemR2⟩) hregI (Finmap.lookup_insert _)) ?_
    refine Step.exec_seq (by
      simpa [hregK, itemR4, rows_insert_same] using
        Step.exec_write rItem lowField rKey (s := ⟨regF, h2.insert itemA itemR3⟩) hregI (Finmap.lookup_insert _)) ?_
    refine Step.exec_seq (by
      simpa [hregK, itemR5, rows_insert_same] using
        Step.exec_write rItem highField rKey (s := ⟨regF, h2.insert itemA itemR4⟩) hregI (Finmap.lookup_insert _)) ?_
    refine Step.exec_seq (by
      simpa [hregP, itemR, rows_insert_same] using
        Step.exec_write rItem payloadField rPay (s := ⟨regF, h2.insert itemA itemR5⟩) hregI (Finmap.lookup_insert _)) ?_
    refine Step.exec_seq (by
      simpa [hregR, rootR1] using
        Step.exec_write rRoot prevField rRoot (s := ⟨regF, h2.insert itemA itemR⟩) hregR hlkR_afterI) ?_
    refine Step.exec_seq (by
      simpa [hregN, rootR2, rows_insert_same] using
        Step.exec_write rRoot nextField rNull (s := ⟨regF, (h2.insert itemA itemR).insert rootA rootR1⟩) hregR (Finmap.lookup_insert _)) ?_
    refine Step.exec_seq (by
      simpa [hregR, rootR3, rows_insert_same] using
        Step.exec_write rRoot parentField rRoot (s := ⟨regF, (h2.insert itemA itemR).insert rootA rootR2⟩) hregR (Finmap.lookup_insert _)) ?_
    simpa [Step.seqList, hregI, rootR, rows_insert_same, hheapF, t] using
      Step.exec_write rRoot item0Field rItem (s := ⟨regF, (h2.insert itemA itemR).insert rootA rootR3⟩) hregR (Finmap.lookup_insert _)
  have hrun := (createSingletonStep.sound rGuard hexec).1
  have hallocs : createSingletonStep.allocs = 2 := rfl
  rw [hallocs] at hrun
  let it : Item := ⟨itemA, k, pay⟩
  let tree : NTree 0 := ⟨rootA, [it], by simp, by simp⟩
  have hmodel : Tree24Model rootA [it] 1 owned := by
    refine ⟨0, tree, rfl, rfl, ?_, by simp, ?_, ?_, ?_, ?_, by simp [tree, NTree.credit, degreeCredit]⟩
    · simp [tree, NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs, NTree.nodeLevels,
        NTree.levelAt, NTree.inOrder, it, hneIR]
    · ext a
      simp [owned, tree, NTree.allAddrs, NTree.allItemAddrs, NTree.allNodeAddrs, NTree.nodeLevels,
        NTree.levelAt, NTree.inOrder, it, Finmap.mem_keys]
      tauto
    · refine ⟨⟨rootR, Finmap.lookup_insert _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [rootR, rootR3, rootR2, rootR1, rootR0, parentField, item0Field, lowField, tree, NTree.rootAddr]
      · simp [rootR, rootR3, rootR2, rootR1, rootR0, child0Field, prevField, nextField, parentField, item0Field, lowField]
      · simp [rootR, rootR3, rootR2, rootR1, rootR0, child1Field, prevField, nextField, parentField, item0Field, lowField]
      · simp [rootR, rootR3, rootR2, rootR1, rootR0, child2Field, prevField, nextField, parentField, item0Field, lowField]
      · simp [rootR, rootR3, rootR2, rootR1, rootR0, child3Field, prevField, nextField, parentField, item0Field, lowField]
      · simp [rootR, item0Field, optPtr, tree, it]
      · simp [rootR, rootR3, rootR2, rootR1, rootR0, item1Field, highField, prevField, nextField, parentField, item0Field, lowField, optPtr, tree]
      · simp [rootR, rootR3, rootR2, rootR1, rootR0, item2Field, payloadField, prevField, nextField, parentField, item0Field, lowField, optPtr, tree]
      · intro x hx
        have hxEq : x = it := by simpa [tree] using hx
        subst hxEq
        refine ⟨itemR, by rw [Finmap.lookup_insert_of_ne _ hneIR]; exact Finmap.lookup_insert _,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [itemR, itemR5, itemR4, itemR3, parentField, lowField, highField, payloadField, tree]
        · simp [itemR, itemR5, itemR4, itemR3, itemR2, itemR1, itemR0, child0Field, prevField, nextField, parentField, lowField, highField, payloadField]
        · simp [itemR, itemR5, itemR4, itemR3, itemR2, itemR1, itemR0, child1Field, prevField, nextField, parentField, lowField, highField, payloadField]
        · simp [itemR, itemR5, itemR4, itemR3, itemR2, itemR1, itemR0, child2Field, prevField, nextField, parentField, lowField, highField, payloadField]
        · simp [itemR, itemR5, itemR4, itemR3, itemR2, itemR1, itemR0, child3Field, prevField, nextField, parentField, lowField, highField, payloadField]
        · simp [itemR, itemR5, itemR4, lowField, highField, payloadField, it]
        · simp [itemR, itemR5, highField, payloadField, it]
        · simp [itemR, it]
    · intro i hi
      have hi0 : i = 0 := by simp [tree, NTree.inOrder] at hi; omega
      subst hi0
      refine ⟨itemR, by rw [show (tree.inOrder.map Item.addr)[0] = itemA from rfl,
        Finmap.lookup_insert_of_ne _ hneIR]; exact Finmap.lookup_insert _, ?_, ?_⟩
      · simp [itemR, itemR5, itemR4, itemR3, itemR2, itemR1, prevField, nextField, parentField, lowField, highField, payloadField, optPtr, tree, NTree.inOrder, it]
      · simp [itemR, itemR5, itemR4, itemR3, itemR2, nextField, parentField, lowField, highField, payloadField, optPtr, tree, NTree.inOrder]
    · intro d hd
      have hd0 : d = 0 := by omega
      subst hd0
      intro i hi
      have hi0 : i = 0 := by simp [tree, NTree.levelAt] at hi; omega
      subst hi0
      refine ⟨rootR, by rw [show (tree.levelAt 0)[0] = rootA from rfl]; exact Finmap.lookup_insert _, ?_, ?_⟩
      · simp [rootR, rootR3, rootR2, rootR1, prevField, nextField, parentField, item0Field, lowField, optPtr, tree, NTree.levelAt]
      · simp [rootR, rootR3, rootR2, nextField, parentField, item0Field, lowField, optPtr, tree, NTree.levelAt]
  exact ⟨t, owned, rootA, itemA, hrun, rfl, hdisj, hregR, hregI, hmodel, ⟨[it], rfl, rfl, rfl, hmodel⟩⟩

/-! #### Reusable DLL `Step` Subroutines (`dllSpliceAfter`, `dllSpliceBefore`, `dllUnlinkFree`) -/

def dllSpliceAfterStep (rTarget rNew rNxt : Fin R) : Step R 10 :=
  Step.seqList [
    .read rTarget nextField rNxt,
    .write rNew prevField rTarget,
    .write rNew nextField rNxt,
    .write rTarget nextField rNew,
    .ifEq rNxt rNull .skip (.write rNxt prevField rNew)
  ]

def dllSpliceBeforeStep (rTarget rNew rPrv : Fin R) : Step R 10 :=
  Step.seqList [
    .read rTarget prevField rPrv,
    .write rNew nextField rTarget,
    .write rTarget prevField rNew,
    .ifEq rPrv rTarget
      (.write rNew prevField rNew)
      (.seq (.write rNew prevField rPrv) (.write rPrv nextField rNew))
  ]

def dllUnlinkFreeStep (rDead rPrv rNxt : Fin R) : Step R 10 :=
  Step.seqList [
    .read rDead prevField rPrv,
    .read rDead nextField rNxt,
    .ifEq rPrv rDead
      (.ifEq rNxt rNull .skip (.write rNxt prevField rNxt))
      (.seq (.write rPrv nextField rNxt)
        (.ifEq rNxt rNull .skip (.write rNxt prevField rPrv))),
    .free rDead
  ]

/-- Framed execution of `dllSpliceAfterStep`: splices `y` after `x` in `pre ++ [x] ++ suf`,
preserves all non-DLL fields (`2..9`) everywhere, and preserves all unrelated DLLs. -/
theorem dllSpliceAfterStep_exec {rT rN rX : Fin R}
    (hTX : rT ≠ rX) (hNX : rN ≠ rX) (hXNull : rX ≠ rNull)
    (s : Store24) (owned frame : Rows) (pre suf : List ℕ) (x y : ℕ)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregT : s.reg rT = .ptr x) (hregN : s.reg rN = .ptr y) (hregNull : s.reg rNull = .nil)
    (hd : DLLAt owned (pre ++ [x] ++ suf))
    (hnd : (pre ++ [x] ++ suf).Nodup)
    (hyMem : y ∈ owned.keys) (hyNotIn : y ∉ pre ++ [x] ++ suf) :
    ∃ owned',
      (dllSpliceAfterStep rT rN rX).exec s =
        some ⟨Function.update s.reg rX (optPtr suf.head?), owned' ∪ frame⟩ ∧
      owned'.Disjoint frame ∧
      owned'.keys = owned.keys ∧
      DLLAt owned' (pre ++ [x, y] ++ suf) ∧
      (∀ a, AgreeStruct owned owned' a) ∧
      (∀ a, a ≠ x → a ≠ y → (∀ s0 ss, suf = s0 :: ss → a ≠ s0) → owned'.lookup a = owned.lookup a) := by
  have hxIdx : pre.length < (pre ++ [x] ++ suf).length := by simp
  obtain ⟨rx, hlx, hpx, hnx⟩ := hd pre.length hxIdx
  have hxGet : (pre ++ [x] ++ suf)[pre.length]'hxIdx = x := by
    have h1 : (pre ++ [x] ++ suf)[pre.length]? = some x := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
    exact Option.some.inj ((List.getElem?_eq_getElem hxIdx).symm.trans h1)
  rw [hxGet] at hlx
  have hnxEq : (pre ++ [x] ++ suf)[pre.length + 1]? = suf.head? := by
    rw [List.getElem?_append_right (by simp)]
    simp [List.head?_eq_getElem?]
  rw [hnxEq] at hnx
  have hpxEq : (pre ++ [x] ++ suf)[pre.length - 1]? = (if pre = [] then some x else pre.getLast?) := by
    cases hpre : pre with
    | nil => simp
    | cons p ps =>
        rw [List.append_assoc, List.getElem?_append_left (by simp)]
        simp [List.getLast?_eq_getElem?]
  rw [hpxEq] at hpx
  obtain ⟨ry, hly⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hyMem)
  have hxyNe : x ≠ y := fun eq => hyNotIn (by simp [eq])
  have hyxNe : y ≠ x := hxyNe.symm
  have hxNotF : x ∉ frame := fun hf => hdisj x (Finmap.mem_of_lookup_eq_some hlx) hf
  have hyNotF : y ∉ frame := fun hf => hdisj y (Finmap.mem_of_lookup_eq_some hly) hf
  let reg1 := Function.update s.reg rX (optPtr suf.head?)
  have hr1T : reg1 rT = .ptr x := by dsimp only [reg1]; rw [Function.update_of_ne hTX]; exact hregT
  have hr1N : reg1 rN = .ptr y := by dsimp only [reg1]; rw [Function.update_of_ne hNX]; exact hregN
  have hr1X : reg1 rX = optPtr suf.head? := Function.update_self ..
  have hr1Null : reg1 rNull = .nil := by dsimp only [reg1]; rw [Function.update_of_ne hXNull.symm]; exact hregNull
  let ry1 : Record := Function.update ry prevField (.ptr x)
  let ry2 : Record := Function.update ry1 nextField (optPtr suf.head?)
  let rx1 : Record := Function.update rx nextField (.ptr y)
  let o1 : Rows := owned.insert y ry1
  let o2 : Rows := owned.insert y ry2
  let o3 : Rows := o2.insert x rx1
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hdisj hyNotF
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hdisj hyNotF
  have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hd2 hxNotF
  have hst1 : (Step.read rT nextField rX).exec s = some ⟨reg1, owned ∪ frame⟩ := by
    have h := Step.exec_read rT nextField rX (s := s) hregT (hheap ▸ lookup_union_owned hlx)
    rw [Store.put, hnx, hheap] at h; exact h
  have hst2 : (Step.write rN prevField rT).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg1, o1 ∪ frame⟩ := by
    simpa [hr1T, ry1, o1, rows_insert_union hyNotF] using
      Step.exec_write rN prevField rT (s := ⟨reg1, owned ∪ frame⟩) hr1N (lookup_union_owned hly)
  have hst3 : (Step.write rN nextField rX).exec ⟨reg1, o1 ∪ frame⟩ = some ⟨reg1, o2 ∪ frame⟩ := by
    simpa [hr1X, ry2, o2, o1, rows_insert_union hyNotF, rows_insert_same] using
      Step.exec_write rN nextField rX (s := ⟨reg1, o1 ∪ frame⟩) hr1N (lookup_union_owned (Finmap.lookup_insert _))
  have hlkX2 : o2.lookup x = some rx := by rw [Finmap.lookup_insert_of_ne _ hxyNe]; exact hlx
  have hst4 : (Step.write rT nextField rN).exec ⟨reg1, o2 ∪ frame⟩ = some ⟨reg1, o3 ∪ frame⟩ := by
    simpa [hr1N, rx1, o3, rows_insert_union hxNotF] using
      Step.exec_write rT nextField rN (s := ⟨reg1, o2 ∪ frame⟩) hr1T (lookup_union_owned hlkX2)
  have hag3 : ∀ a, AgreeStruct owned o3 a := by
    intro a
    have h1 : AgreeStruct owned o1 a := agreeStruct_insert_dll hly (by decide : prevField.val < 2) a
    have h2 : AgreeStruct o1 o2 a := by
      have := agreeStruct_insert_dll (h := o1) (w := optPtr suf.head?)
        (Finmap.lookup_insert _) (by decide : nextField.val < 2) a
      simpa [o2, o1, ry2, rows_insert_same] using this
    have h3 : AgreeStruct o2 o3 a := agreeStruct_insert_dll hlkX2 (by decide : nextField.val < 2) a
    exact agreeStruct_trans (agreeStruct_trans h1 h2) h3
  have hkeys3 : o3.keys = owned.keys := by
    ext a
    simp [o3, o2, Finmap.mem_keys, Finmap.mem_insert]
    exact ⟨by rintro (rfl | rfl | hm)
              · exact Finmap.mem_of_lookup_eq_some hlx
              · exact Finmap.mem_of_lookup_eq_some hly
              · exact hm,
           fun hm => .inr (.inr hm)⟩
  cases hsuf : suf with
  | nil =>
      have hst5 : (Step.ifEq rX rNull .skip (.write rX prevField rN)).exec ⟨reg1, o3 ∪ frame⟩ =
          some ⟨reg1, o3 ∪ frame⟩ :=
        Step.exec_ifEq_true (by simp [hr1X, hr1Null, hsuf, optPtr]) (Step.exec_skip _)
      refine ⟨o3, ?_, hd3, hkeys3, ?_, hag3, ?_⟩
      · have hex := Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 (Step.exec_seq hst4 hst5)))
        simpa [dllSpliceAfterStep, Step.seqList, reg1, hsuf] using hex
      · apply DLLAt.insertAfter (hsuf ▸ hd)
        · refine ⟨rx1, Finmap.lookup_insert _, ?_, by simp [rx1]⟩
          simp only [rx1, Function.update_of_ne (by decide : prevField ≠ nextField), hpx]
        · refine ⟨ry2, by rw [Finmap.lookup_insert_of_ne _ hyxNe]; exact Finmap.lookup_insert _,
            by simp [ry2, ry1, prevField, nextField], by simp [ry2, hsuf, optPtr]⟩
        · intro _ _ h; cases h
        · intro a ha r1 hr1
          have hneX : a ≠ x := by
            intro eq; subst eq
            rw [hsuf] at hnd
            have h1 := List.nodup_append.mp hnd
            have h2 := List.nodup_append.mp h1.1
            exact h2.2.2 a ha a (by simp) rfl
          have hneY : a ≠ y := fun eq => hyNotIn (by subst eq; simp [ha])
          refine ⟨r1, ?_, rfl, rfl⟩
          rw [Finmap.lookup_insert_of_ne _ hneX, Finmap.lookup_insert_of_ne _ hneY]; exact hr1
        · intro a ha; simp at ha
      · intro a hax hay _
        rw [Finmap.lookup_insert_of_ne _ hax, Finmap.lookup_insert_of_ne _ hay]
  | cons s0 ss =>
      have hs0Idx : pre.length + 1 < (pre ++ [x] ++ suf).length := by rw [hsuf]; simp
      obtain ⟨rs0, hls0, _, hns0⟩ := hd (pre.length + 1) hs0Idx
      have hs0Get : (pre ++ [x] ++ suf)[pre.length + 1]'hs0Idx = s0 := by
        have h1 : (pre ++ [x] ++ suf)[pre.length + 1]? = some s0 := by
          rw [List.getElem?_append_right (by simp), hsuf]; simp
        exact Option.some.inj ((List.getElem?_eq_getElem hs0Idx).symm.trans h1)
      rw [hs0Get] at hls0
      have hns0Eq : (pre ++ [x] ++ suf)[pre.length + 1 + 1]? = ss.head? := by
        rw [List.getElem?_append_right (by simp), hsuf]
        have : pre.length + 1 + 1 - (pre ++ [x]).length = 1 := by simp
        rw [this]; simp [List.head?_eq_getElem?]
      rw [hns0Eq] at hns0
      have hs0NeX : s0 ≠ x := by
        intro eq; subst eq
        rw [hsuf] at hnd
        have h1 := List.nodup_append.mp hnd
        exact h1.2.2 s0 (by simp) s0 (by simp) rfl
      have hs0NeY : s0 ≠ y := fun eq => hyNotIn (by simp [hsuf, eq])
      have hs0NotF : s0 ∉ frame := fun hf => hdisj s0 (Finmap.mem_of_lookup_eq_some hls0) hf
      have hlkS3 : o3.lookup s0 = some rs0 := by
        rw [Finmap.lookup_insert_of_ne _ hs0NeX, Finmap.lookup_insert_of_ne _ hs0NeY]; exact hls0
      let rs0' : Record := Function.update rs0 prevField (.ptr y)
      let o4 : Rows := o3.insert s0 rs0'
      have hd4 : o4.Disjoint frame := rows_disjoint_insert_left hd3 hs0NotF
      have hst5 : (Step.ifEq rX rNull .skip (.write rX prevField rN)).exec ⟨reg1, o3 ∪ frame⟩ =
          some ⟨reg1, o4 ∪ frame⟩ := by
        apply Step.exec_ifEq_false (by simp [hr1X, hr1Null, hsuf, optPtr])
        simpa [hr1X, hr1N, hsuf, optPtr, rs0', o4, rows_insert_union hs0NotF] using
          Step.exec_write rX prevField rN (s := ⟨reg1, o3 ∪ frame⟩)
            (show reg1 rX = .ptr s0 by simp [hr1X, hsuf, optPtr]) (lookup_union_owned hlkS3)
      have hag4 : ∀ a, AgreeStruct owned o4 a := fun a =>
        agreeStruct_trans (hag3 a) (agreeStruct_insert_dll hlkS3 (by decide : prevField.val < 2) a)
      have hkeys4 : o4.keys = owned.keys := by
        ext a
        simp only [o4, Finmap.mem_keys, Finmap.mem_insert]
        constructor
        · rintro (rfl | hm)
          · exact Finmap.mem_of_lookup_eq_some hls0
          · exact Finmap.mem_keys.mp (hkeys3 ▸ Finmap.mem_keys.mpr hm)
        · intro hm
          exact .inr (Finmap.mem_keys.mp (hkeys3.symm ▸ Finmap.mem_keys.mpr hm))
      refine ⟨o4, ?_, hd4, hkeys4, ?_, hag4, ?_⟩
      · have hex := Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 (Step.exec_seq hst4 hst5)))
        simpa [dllSpliceAfterStep, Step.seqList, reg1, hsuf] using hex
      · apply DLLAt.insertAfter (hsuf ▸ hd)
        · refine ⟨rx1, by rw [Finmap.lookup_insert_of_ne _ hs0NeX.symm]; exact Finmap.lookup_insert _,
            by simp only [rx1, Function.update_of_ne (by decide : prevField ≠ nextField), hpx], by simp [rx1]⟩
        · refine ⟨ry2, by rw [Finmap.lookup_insert_of_ne _ hs0NeY.symm, Finmap.lookup_insert_of_ne _ hyxNe]; exact Finmap.lookup_insert _,
            by simp [ry2, ry1, prevField, nextField], by simp [ry2, hsuf, optPtr]⟩
        · intro s' ss' hEq
          cases hEq
          refine ⟨rs0', Finmap.lookup_insert _, by simp [rs0'],
            by simp only [rs0', Function.update_of_ne (by decide : nextField ≠ prevField), hns0]⟩
        · intro a ha r1 hr1
          rw [hsuf] at hnd
          have h1 := List.nodup_append.mp hnd
          have h2 := List.nodup_append.mp h1.1
          have hneX : a ≠ x := fun eq => h2.2.2 a ha x (by simp) eq
          have hneS : a ≠ s0 := fun eq => h1.2.2 a (by simp [ha]) s0 (by simp) eq
          have hneY : a ≠ y := fun eq => hyNotIn (by subst eq; simp [ha])
          refine ⟨r1, ?_, rfl, rfl⟩
          rw [Finmap.lookup_insert_of_ne _ hneS, Finmap.lookup_insert_of_ne _ hneX,
            Finmap.lookup_insert_of_ne _ hneY]; exact hr1
        · intro a ha r1 hr1
          have haSS : a ∈ ss := by simpa using ha
          rw [hsuf] at hnd
          have h1 := List.nodup_append.mp hnd
          have h2 := List.nodup_cons.mp h1.2.1
          have hneS : a ≠ s0 := fun eq => h2.1 (eq ▸ haSS)
          have hneX : a ≠ x := fun eq => h1.2.2 x (by simp) a (by simp [haSS]) eq.symm
          have hneY : a ≠ y := fun eq => hyNotIn (by subst eq; simp [hsuf, haSS])
          refine ⟨r1, ?_, rfl, rfl⟩
          rw [Finmap.lookup_insert_of_ne _ hneS, Finmap.lookup_insert_of_ne _ hneX,
            Finmap.lookup_insert_of_ne _ hneY]; exact hr1
      · intro a hax hay has
        have hneS : a ≠ s0 := has s0 ss rfl
        rw [Finmap.lookup_insert_of_ne _ hneS, Finmap.lookup_insert_of_ne _ hax,
          Finmap.lookup_insert_of_ne _ hay]

/-- Framed execution of `dllSpliceBeforeStep`: splices `y` before `x` in `pre ++ [x] ++ suf`. -/
theorem dllSpliceBeforeStep_exec {rT rN rP : Fin R}
    (hTP : rT ≠ rP) (hNP : rN ≠ rP)
    (s : Store24) (owned frame : Rows) (pre suf : List ℕ) (x y : ℕ)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregT : s.reg rT = .ptr x) (hregN : s.reg rN = .ptr y)
    (hd : DLLAt owned (pre ++ [x] ++ suf))
    (hnd : (pre ++ [x] ++ suf).Nodup)
    (hyMem : y ∈ owned.keys) (hyNotIn : y ∉ pre ++ [x] ++ suf) :
    ∃ owned',
      (dllSpliceBeforeStep rT rN rP).exec s =
        some ⟨Function.update s.reg rP (optPtr (if pre = [] then some x else pre.getLast?)), owned' ∪ frame⟩ ∧
      owned'.Disjoint frame ∧
      owned'.keys = owned.keys ∧
      DLLAt owned' (pre ++ [y, x] ++ suf) ∧
      (∀ a, AgreeStruct owned owned' a) ∧
      (∀ a, a ≠ x → a ≠ y → (∀ p ps, pre = ps ++ [p] → a ≠ p) → owned'.lookup a = owned.lookup a) := by
  have hxIdx : pre.length < (pre ++ [x] ++ suf).length := by simp
  obtain ⟨rx, hlx, hpx, hnx⟩ := hd pre.length hxIdx
  have hxGet : (pre ++ [x] ++ suf)[pre.length]'hxIdx = x := by
    have h1 : (pre ++ [x] ++ suf)[pre.length]? = some x := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
    exact Option.some.inj ((List.getElem?_eq_getElem hxIdx).symm.trans h1)
  rw [hxGet] at hlx
  have hnxEq : (pre ++ [x] ++ suf)[pre.length + 1]? = suf.head? := by
    rw [List.getElem?_append_right (by simp)]; simp [List.head?_eq_getElem?]
  rw [hnxEq] at hnx
  have hpxEq : (pre ++ [x] ++ suf)[pre.length - 1]? = (if pre = [] then some x else pre.getLast?) := by
    cases hpre : pre with
    | nil => simp
    | cons p ps =>
        rw [List.append_assoc, List.getElem?_append_left (by simp)]
        simp [List.getLast?_eq_getElem?]
  rw [hpxEq] at hpx
  obtain ⟨ry, hly⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hyMem)
  have hxyNe : x ≠ y := fun eq => hyNotIn (by simp [eq])
  have hyxNe : y ≠ x := hxyNe.symm
  have hxNotF : x ∉ frame := fun hf => hdisj x (Finmap.mem_of_lookup_eq_some hlx) hf
  have hyNotF : y ∉ frame := fun hf => hdisj y (Finmap.mem_of_lookup_eq_some hly) hf
  let prvW := optPtr (if pre = [] then some x else pre.getLast?)
  let reg1 := Function.update s.reg rP prvW
  have hr1T : reg1 rT = .ptr x := by dsimp only [reg1]; rw [Function.update_of_ne hTP]; exact hregT
  have hr1N : reg1 rN = .ptr y := by dsimp only [reg1]; rw [Function.update_of_ne hNP]; exact hregN
  have hr1P : reg1 rP = prvW := Function.update_self ..
  let ry1 : Record := Function.update ry nextField (.ptr x)
  let rx1 : Record := Function.update rx prevField (.ptr y)
  let o1 : Rows := owned.insert y ry1
  let o2 : Rows := o1.insert x rx1
  have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hdisj hyNotF
  have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hd1 hxNotF
  have hst1 : (Step.read rT prevField rP).exec s = some ⟨reg1, owned ∪ frame⟩ := by
    have h := Step.exec_read rT prevField rP (s := s) hregT (hheap ▸ lookup_union_owned hlx)
    rw [Store.put, hpx, hheap] at h; exact h
  have hst2 : (Step.write rN nextField rT).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg1, o1 ∪ frame⟩ := by
    simpa [hr1T, ry1, o1, rows_insert_union hyNotF] using
      Step.exec_write rN nextField rT (s := ⟨reg1, owned ∪ frame⟩) hr1N (lookup_union_owned hly)
  have hlkX1 : o1.lookup x = some rx := by rw [Finmap.lookup_insert_of_ne _ hxyNe]; exact hlx
  have hst3 : (Step.write rT prevField rN).exec ⟨reg1, o1 ∪ frame⟩ = some ⟨reg1, o2 ∪ frame⟩ := by
    simpa [hr1N, rx1, o2, rows_insert_union hxNotF] using
      Step.exec_write rT prevField rN (s := ⟨reg1, o1 ∪ frame⟩) hr1T (lookup_union_owned hlkX1)
  have hlkY2 : o2.lookup y = some ry1 := by
    rw [Finmap.lookup_insert_of_ne _ hyxNe]; exact Finmap.lookup_insert _
  have hag2 : ∀ a, AgreeStruct owned o2 a := fun a =>
    agreeStruct_trans (agreeStruct_insert_dll hly (by decide : nextField.val < 2) a)
      (agreeStruct_insert_dll hlkX1 (by decide : prevField.val < 2) a)
  by_cases hpreNil : pre = []
  · subst hpreNil
    let ry2 : Record := Function.update ry1 prevField (.ptr y)
    let o3 : Rows := o2.insert y ry2
    have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hd2 hyNotF
    have hst4 : (Step.ifEq rP rT (.write rN prevField rN)
        (.seq (.write rN prevField rP) (.write rP nextField rN))).exec ⟨reg1, o2 ∪ frame⟩ =
        some ⟨reg1, o3 ∪ frame⟩ := by
      apply Step.exec_ifEq_true (by simp [hr1P, hr1T, prvW, optPtr])
      simpa [hr1N, ry2, o3, rows_insert_union hyNotF] using
        Step.exec_write rN prevField rN (s := ⟨reg1, o2 ∪ frame⟩) hr1N (lookup_union_owned hlkY2)
    have hkeys3 : o3.keys = owned.keys := by
      ext a
      simp only [o3, o2, o1, Finmap.mem_keys, Finmap.mem_insert]
      exact ⟨by rintro (rfl | rfl | rfl | hm)
                · exact Finmap.mem_of_lookup_eq_some hly
                · exact Finmap.mem_of_lookup_eq_some hlx
                · exact Finmap.mem_of_lookup_eq_some hly
                · exact hm,
             fun hm => .inr (.inr (.inr hm))⟩
    refine ⟨o3, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 hst4)),
      hd3, hkeys3, ?_, fun a => agreeStruct_trans (hag2 a)
        (agreeStruct_insert_dll hlkY2 (by decide : prevField.val < 2) a), ?_⟩
    · apply DLLAt.insertBefore hd
      · intro _ _ h; simp at h
      · refine ⟨ry2, Finmap.lookup_insert _, by simp [ry2, optPtr], by simp [ry2, ry1, prevField, nextField]⟩
      · refine ⟨rx1, by rw [Finmap.lookup_insert_of_ne _ hxyNe]; exact Finmap.lookup_insert _,
          by simp [rx1], by simp only [rx1, Function.update_of_ne (by decide : nextField ≠ prevField), hnx]⟩
      · intro a ha; simp at ha
      · intro a ha r1 hr1
        have hneX : a ≠ x := by
          intro eq; subst eq
          have h1 := List.nodup_cons.mp (by simpa using hnd)
          exact h1.1 ha
        have hneY : a ≠ y := fun eq => hyNotIn (by subst eq; simp [ha])
        refine ⟨r1, ?_, rfl, rfl⟩
        rw [Finmap.lookup_insert_of_ne _ hneY, Finmap.lookup_insert_of_ne _ hneX,
          Finmap.lookup_insert_of_ne _ hneY]; exact hr1
    · intro a hax hay _
      rw [Finmap.lookup_insert_of_ne _ hay, Finmap.lookup_insert_of_ne _ hax,
        Finmap.lookup_insert_of_ne _ hay]
  · let ps := pre.dropLast
    let p := pre.getLast hpreNil
    have hpreEq : pre = ps ++ [p] := (List.dropLast_append_getLast hpreNil).symm
    have hlastSome : pre.getLast? = some p := by rw [List.getLast?_eq_getLast_of_ne_nil hpreNil]
    have hprvP : prvW = .ptr p := by simp [prvW, hpreNil, hlastSome, optPtr]
    have hpIdx : ps.length < (pre ++ [x] ++ suf).length := by rw [hpreEq]; simp
    obtain ⟨rp, hlp, hpp, _⟩ := hd ps.length hpIdx
    have hpGet : (pre ++ [x] ++ suf)[ps.length]'hpIdx = p := by
      have h1 : (pre ++ [x] ++ suf)[ps.length]? = some p := by
        rw [List.append_assoc, List.getElem?_append_left (by rw [hpreEq]; simp), hpreEq,
          List.getElem?_append_right le_rfl]; simp
      exact Option.some.inj ((List.getElem?_eq_getElem hpIdx).symm.trans h1)
    rw [hpGet] at hlp
    have hppEq : (pre ++ [x] ++ suf)[ps.length - 1]? = (if ps = [] then some p else ps.getLast?) := by
      cases hps : ps with
      | nil =>
          have hlt0 : 0 < pre.length := by rw [hpreEq, hps]; simp
          rw [List.length_nil, Nat.zero_sub, List.append_assoc, List.getElem?_append_left hlt0,
            hpreEq, hps]; simp
      | cons q qs =>
          rw [List.append_assoc, List.getElem?_append_left (by rw [hpreEq, hps]; simp), hpreEq, hps,
            List.getElem?_append_left (by simp)]
          simp [List.getLast?_eq_getElem?]
    rw [hppEq] at hpp
    have hpNeX : p ≠ x := by
      intro eq
      have h1 := List.nodup_append.mp hnd
      have h2 := List.nodup_append.mp h1.1
      exact h2.2.2 p (by rw [hpreEq]; simp) x (by simp) eq
    have hpNeY : p ≠ y := fun eq => hyNotIn (by rw [hpreEq]; simp [eq])
    have hpNotF : p ∉ frame := fun hf => hdisj p (Finmap.mem_of_lookup_eq_some hlp) hf
    let ry2 : Record := Function.update ry1 prevField (.ptr p)
    let o3 : Rows := o2.insert y ry2
    have hlkP3 : o3.lookup p = some rp := by
      rw [Finmap.lookup_insert_of_ne _ hpNeY, Finmap.lookup_insert_of_ne _ hpNeX,
        Finmap.lookup_insert_of_ne _ hpNeY]; exact hlp
    let rp1 : Record := Function.update rp nextField (.ptr y)
    let o4 : Rows := o3.insert p rp1
    have hd3 : o3.Disjoint frame := rows_disjoint_insert_left hd2 hyNotF
    have hd4 : o4.Disjoint frame := rows_disjoint_insert_left hd3 hpNotF
    have hst4 : (Step.ifEq rP rT (.write rN prevField rN)
        (.seq (.write rN prevField rP) (.write rP nextField rN))).exec ⟨reg1, o2 ∪ frame⟩ =
        some ⟨reg1, o4 ∪ frame⟩ := by
      apply Step.exec_ifEq_false (by change reg1 rP ≠ reg1 rT; rw [hr1P, hr1T, hprvP]; exact fun h => hpNeX (Word.ptr.inj h))
      refine Step.exec_seq (by
        simpa [hr1P, hprvP, ry2, o3, rows_insert_union hyNotF] using
          Step.exec_write rN prevField rP (s := ⟨reg1, o2 ∪ frame⟩) hr1N (lookup_union_owned hlkY2)) ?_
      simpa [hr1N, rp1, o4, rows_insert_union hpNotF] using
        Step.exec_write rP nextField rN (s := ⟨reg1, o3 ∪ frame⟩) (by change reg1 rP = .ptr p; rw [hr1P, hprvP]) (lookup_union_owned hlkP3)
    have hkeys4 : o4.keys = owned.keys := by
      ext a
      simp only [o4, o3, o2, o1, Finmap.mem_keys, Finmap.mem_insert]
      exact ⟨by rintro (rfl | rfl | rfl | rfl | hm)
                · exact Finmap.mem_of_lookup_eq_some hlp
                · exact Finmap.mem_of_lookup_eq_some hly
                · exact Finmap.mem_of_lookup_eq_some hlx
                · exact Finmap.mem_of_lookup_eq_some hly
                · exact hm,
             fun hm => .inr (.inr (.inr (.inr hm)))⟩
    have hag4 : ∀ a, AgreeStruct owned o4 a := fun a =>
      agreeStruct_trans (agreeStruct_trans (hag2 a)
        (agreeStruct_insert_dll hlkY2 (by decide : prevField.val < 2) a))
        (agreeStruct_insert_dll hlkP3 (by decide : nextField.val < 2) a)
    refine ⟨o4, Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 hst4)),
      hd4, hkeys4, ?_, hag4, ?_⟩
    · apply DLLAt.insertBefore hd
      · intro p' ps' hEq
        have hpeq : p' = p ∧ ps' = ps := by
          have := hEq.symm.trans hpreEq
          have hl := List.append_inj_right' this rfl
          have hr := List.append_inj_left' this rfl
          exact ⟨by simpa using hl, hr⟩
        rcases hpeq with ⟨rfl, rfl⟩
        exact ⟨rp1, Finmap.lookup_insert _,
          by simp only [rp1, Function.update_of_ne (by decide : prevField ≠ nextField), hpp], by simp [rp1]⟩
      · refine ⟨ry2, by rw [Finmap.lookup_insert_of_ne _ hpNeY.symm]; exact Finmap.lookup_insert _,
          by simp [ry2, hpreNil, hlastSome, optPtr], by simp [ry2, ry1, prevField, nextField]⟩
      · refine ⟨rx1, by rw [Finmap.lookup_insert_of_ne _ hpNeX.symm, Finmap.lookup_insert_of_ne _ hxyNe]; exact Finmap.lookup_insert _,
          by simp [rx1], by simp only [rx1, Function.update_of_ne (by decide : nextField ≠ prevField), hnx]⟩
      · intro a ha r1 hr1
        have haPs : a ∈ ps := by simpa [ps] using ha
        have h1 := List.nodup_append.mp hnd
        have h2 := List.nodup_append.mp h1.1
        have h3 := List.nodup_append.mp (hpreEq ▸ h2.1)
        have hneP : a ≠ p := fun eq => h3.2.2 a haPs p (by simp) eq
        have hneX : a ≠ x := fun eq => h2.2.2 a (by rw [hpreEq]; simp [haPs]) x (by simp) eq
        have hneY : a ≠ y := fun eq => hyNotIn (by subst eq; rw [hpreEq]; simp [haPs])
        refine ⟨r1, ?_, rfl, rfl⟩
        rw [Finmap.lookup_insert_of_ne _ hneP, Finmap.lookup_insert_of_ne _ hneY,
          Finmap.lookup_insert_of_ne _ hneX, Finmap.lookup_insert_of_ne _ hneY]; exact hr1
      · intro a ha r1 hr1
        have h1 := List.nodup_append.mp hnd
        have hneP : a ≠ p := fun eq => h1.2.2 p (by rw [hpreEq]; simp) a ha eq.symm
        have hneX : a ≠ x := fun eq => h1.2.2 x (by simp) a ha eq.symm
        have hneY : a ≠ y := fun eq => hyNotIn (by subst eq; simp [ha])
        refine ⟨r1, ?_, rfl, rfl⟩
        rw [Finmap.lookup_insert_of_ne _ hneP, Finmap.lookup_insert_of_ne _ hneY,
          Finmap.lookup_insert_of_ne _ hneX, Finmap.lookup_insert_of_ne _ hneY]; exact hr1
    · intro a hax hay hap
      have hneP : a ≠ p := hap p ps hpreEq
      rw [Finmap.lookup_insert_of_ne _ hneP, Finmap.lookup_insert_of_ne _ hay,
        Finmap.lookup_insert_of_ne _ hax, Finmap.lookup_insert_of_ne _ hay]

/-- Framed execution of `dllUnlinkFreeStep`: unlinks `x` from `pre ++ [x] ++ suf` and
executes real hardware `.release` (`Step.free`), erasing `x` from `owned`! -/
theorem dllUnlinkFreeStep_exec {rD rP rN : Fin R}
    (hDP : rD ≠ rP) (hDN : rD ≠ rN) (hPN : rP ≠ rN) (hPNull : rP ≠ rNull) (hNNull : rN ≠ rNull)
    (s : Store24) (owned frame : Rows) (pre suf : List ℕ) (x : ℕ)
    (hheap : s.heap = owned ∪ frame) (hdisj : owned.Disjoint frame)
    (hregD : s.reg rD = .ptr x) (hregNull : s.reg rNull = .nil)
    (hd : DLLAt owned (pre ++ [x] ++ suf))
    (hnd : (pre ++ [x] ++ suf).Nodup) :
    ∃ owned',
      (dllUnlinkFreeStep rD rP rN).exec s =
        some ⟨Function.update (Function.update s.reg rP
          (optPtr (if pre = [] then some x else pre.getLast?))) rN (optPtr suf.head?),
          owned' ∪ frame⟩ ∧
      owned'.Disjoint frame ∧
      owned'.keys = owned.keys.erase x ∧
      DLLAt owned' (pre ++ suf) ∧
      (∀ a, a ≠ x → AgreeStruct owned owned' a) ∧
      (∀ a, a ≠ x → (∀ p ps, pre = ps ++ [p] → a ≠ p) → (∀ s0 ss, suf = s0 :: ss → a ≠ s0) →
        owned'.lookup a = owned.lookup a) := by
  have hxIdx : pre.length < (pre ++ [x] ++ suf).length := by simp
  obtain ⟨rx, hlx, hpx, hnx⟩ := hd pre.length hxIdx
  have hxGet : (pre ++ [x] ++ suf)[pre.length]'hxIdx = x := by
    have h1 : (pre ++ [x] ++ suf)[pre.length]? = some x := by
      rw [List.append_assoc, List.getElem?_append_right le_rfl]; simp
    exact Option.some.inj ((List.getElem?_eq_getElem hxIdx).symm.trans h1)
  rw [hxGet] at hlx
  have hnxEq : (pre ++ [x] ++ suf)[pre.length + 1]? = suf.head? := by
    rw [List.getElem?_append_right (by simp)]; simp [List.head?_eq_getElem?]
  rw [hnxEq] at hnx
  have hpxEq : (pre ++ [x] ++ suf)[pre.length - 1]? = (if pre = [] then some x else pre.getLast?) := by
    cases hpre : pre with
    | nil => simp
    | cons p ps =>
        rw [List.append_assoc, List.getElem?_append_left (by simp)]
        simp [List.getLast?_eq_getElem?]
  rw [hpxEq] at hpx
  have hxNotF : x ∉ frame := fun hf => hdisj x (Finmap.mem_of_lookup_eq_some hlx) hf
  let prvW := optPtr (if pre = [] then some x else pre.getLast?)
  let nxtW := optPtr suf.head?
  let reg1 := Function.update s.reg rP prvW
  let reg2 := Function.update reg1 rN nxtW
  have hr1D : reg1 rD = .ptr x := by dsimp only [reg1]; rw [Function.update_of_ne hDP]; exact hregD
  have hr2D : reg2 rD = .ptr x := by dsimp only [reg2]; rw [Function.update_of_ne hDN]; exact hr1D
  have hr2P : reg2 rP = prvW := by dsimp only [reg2]; rw [Function.update_of_ne hPN]; exact Function.update_self ..
  have hr2N : reg2 rN = nxtW := Function.update_self ..
  have hr2Null : reg2 rNull = .nil := by
    dsimp only [reg2, reg1]; rw [Function.update_of_ne hNNull.symm, Function.update_of_ne hPNull.symm]; exact hregNull
  have hst1 : (Step.read rD prevField rP).exec s = some ⟨reg1, owned ∪ frame⟩ := by
    have h := Step.exec_read rD prevField rP (s := s) hregD (hheap ▸ lookup_union_owned hlx)
    rw [Store.put, hpx, hheap] at h; exact h
  have hst2 : (Step.read rD nextField rN).exec ⟨reg1, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ := by
    have h := Step.exec_read rD nextField rN (s := ⟨reg1, owned ∪ frame⟩) hr1D (lookup_union_owned hlx)
    rw [Store.put, hnx] at h; exact h
  by_cases hpreNil : pre = []
  · subst hpreNil
    cases hsuf : suf with
    | nil =>
        have hst3 : (Step.ifEq rP rD
            (.ifEq rN rNull .skip (.write rN prevField rN))
            (.seq (.write rP nextField rN) (.ifEq rN rNull .skip (.write rN prevField rP)))).exec
            ⟨reg2, owned ∪ frame⟩ = some ⟨reg2, owned ∪ frame⟩ :=
          Step.exec_ifEq_true (by simp [hr2P, hr2D, prvW, optPtr])
            (Step.exec_ifEq_true (by simp [hr2N, hr2Null, nxtW, hsuf, optPtr]) (Step.exec_skip _))
        let oE := owned.erase x
        have hst4 : (Step.free rD).exec ⟨reg2, owned ∪ frame⟩ = some ⟨reg2, oE ∪ frame⟩ := by
          simpa [oE, rows_erase_union hxNotF] using
            Step.exec_free rD (s := ⟨reg2, owned ∪ frame⟩) hr2D (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some hlx)))
        refine ⟨oE, ?_, rows_disjoint_erase_left hdisj, Finmap.keys_erase x owned, ?_,
          fun a ha => agreeStruct_erase_ne ha, fun a ha _ _ => Finmap.lookup_erase_ne ha⟩
        · have hex := Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 hst4))
          simpa [dllUnlinkFreeStep, Step.seqList, reg2, reg1, prvW, nxtW, hsuf] using hex
        · intro i hi; simp at hi
    | cons s0 ss =>
        have hs0Idx : 1 < ([] ++ [x] ++ suf).length := by rw [hsuf]; simp
        obtain ⟨rs0, hls0, _, hns0⟩ := hd 1 hs0Idx
        have hls0' : owned.lookup s0 = some rs0 := by
          rw [show ([] ++ [x] ++ suf)[1]'hs0Idx = s0 by simp [hsuf]] at hls0; exact hls0
        have hns0' : rs0 nextField = optPtr ss.head? := by
          rw [show ([] ++ [x] ++ suf)[1 + 1]? = ss.head? by simp [hsuf, List.head?_eq_getElem?]] at hns0
          exact hns0
        have hnd' : (x :: s0 :: ss).Nodup := by
          simpa [hsuf] using hnd
        have hs0NeX : s0 ≠ x := fun eq => (List.nodup_cons.mp hnd').1 (by simp [eq])
        have hs0NotF : s0 ∉ frame := fun hf => hdisj s0 (Finmap.mem_of_lookup_eq_some hls0') hf
        let rs0' := Function.update rs0 prevField (.ptr s0)
        let o1 := owned.insert s0 rs0'
        let oE := o1.erase x
        have hst3 : (Step.ifEq rP rD
            (.ifEq rN rNull .skip (.write rN prevField rN))
            (.seq (.write rP nextField rN) (.ifEq rN rNull .skip (.write rN prevField rP)))).exec
            ⟨reg2, owned ∪ frame⟩ = some ⟨reg2, o1 ∪ frame⟩ := by
          apply Step.exec_ifEq_true (by simp [hr2P, hr2D, prvW, optPtr])
          apply Step.exec_ifEq_false (by simp [hr2N, hr2Null, nxtW, hsuf, optPtr])
          simpa [hr2N, nxtW, hsuf, optPtr, rs0', o1, rows_insert_union hs0NotF] using
            Step.exec_write rN prevField rN (s := ⟨reg2, owned ∪ frame⟩) (by simp [hr2N, nxtW, hsuf, optPtr])
              (lookup_union_owned hls0')
        have hxMem1 : x ∈ o1 ∪ frame := Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_of_lookup_eq_some hlx))))
        have hst4 : (Step.free rD).exec ⟨reg2, o1 ∪ frame⟩ = some ⟨reg2, oE ∪ frame⟩ := by
          simpa [oE, rows_erase_union hxNotF] using Step.exec_free rD (s := ⟨reg2, o1 ∪ frame⟩) hr2D hxMem1
        have hkeysE : oE.keys = owned.keys.erase x := by
          ext a; simp only [oE, o1, Finmap.keys_erase, Finset.mem_erase, Finmap.mem_keys, Finmap.mem_insert]
          exact ⟨fun ⟨hax, hm⟩ => ⟨hax, hm.elim (fun eq => eq ▸ Finmap.mem_of_lookup_eq_some hls0') id⟩,
            fun ⟨hax, hm⟩ => ⟨hax, .inr hm⟩⟩
        refine ⟨oE, ?_, rows_disjoint_erase_left (rows_disjoint_insert_left hdisj hs0NotF), hkeysE, ?_,
          fun a ha => agreeStruct_trans (agreeStruct_insert_dll hls0' (by decide : prevField.val < 2) a) (agreeStruct_erase_ne ha), ?_⟩
        · have hex := Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 hst4))
          simpa [dllUnlinkFreeStep, Step.seqList, reg2, reg1, prvW, nxtW, hsuf] using hex
        · apply DLLAt.remove (hsuf ▸ hd)
          · intro _ _ h; simp at h
          · intro s' ss' hEq; cases hEq
            refine ⟨rs0', by rw [Finmap.lookup_erase_ne hs0NeX]; exact Finmap.lookup_insert _,
              by simp [rs0', optPtr],
              by simp only [rs0', Function.update_of_ne (by decide : nextField ≠ prevField), hns0']⟩
          · intro a ha; simp at ha
          · intro a ha r1 hr1
            have haSS : a ∈ ss := by simpa using ha
            have h1 := List.nodup_cons.mp hnd'
            have h2 := List.nodup_cons.mp h1.2
            have hneX : a ≠ x := fun eq => h1.1 (by subst eq; simp [haSS])
            have hneS : a ≠ s0 := fun eq => h2.1 (eq ▸ haSS)
            refine ⟨r1, ?_, rfl, rfl⟩
            rw [Finmap.lookup_erase_ne hneX, Finmap.lookup_insert_of_ne _ hneS]; exact hr1
        · intro a hax _ has
          rw [Finmap.lookup_erase_ne hax, Finmap.lookup_insert_of_ne _ (has s0 ss rfl)]
  · let ps := pre.dropLast
    let p := pre.getLast hpreNil
    have hpreEq : pre = ps ++ [p] := (List.dropLast_append_getLast hpreNil).symm
    have hlastSome : pre.getLast? = some p := List.getLast?_eq_getLast_of_ne_nil hpreNil
    have hprvP : prvW = .ptr p := by simp [prvW, hpreNil, hlastSome, optPtr]
    have hpIdx : ps.length < (pre ++ [x] ++ suf).length := by rw [hpreEq]; simp
    obtain ⟨rp, hlp, hpp, _⟩ := hd ps.length hpIdx
    have hpGet : (pre ++ [x] ++ suf)[ps.length]'hpIdx = p := by
      have h1 : (pre ++ [x] ++ suf)[ps.length]? = some p := by
        rw [List.append_assoc, List.getElem?_append_left (by rw [hpreEq]; simp), hpreEq,
          List.getElem?_append_right le_rfl]; simp
      exact Option.some.inj ((List.getElem?_eq_getElem hpIdx).symm.trans h1)
    rw [hpGet] at hlp
    have hppEq : (pre ++ [x] ++ suf)[ps.length - 1]? = (if ps = [] then some p else ps.getLast?) := by
      cases hps : ps with
      | nil =>
          have hlt0 : 0 < pre.length := by rw [hpreEq, hps]; simp
          rw [List.length_nil, Nat.zero_sub, List.append_assoc, List.getElem?_append_left hlt0,
            hpreEq, hps]; simp
      | cons q qs =>
          rw [List.append_assoc, List.getElem?_append_left (by rw [hpreEq, hps]; simp), hpreEq, hps,
            List.getElem?_append_left (by simp)]
          simp [List.getLast?_eq_getElem?]
    rw [hppEq] at hpp
    have hpNeX : p ≠ x := by
      intro eq
      have h1 := List.nodup_append.mp hnd
      have h2 := List.nodup_append.mp h1.1
      exact h2.2.2 p (by rw [hpreEq]; simp) x (by simp) eq
    have hpNotF : p ∉ frame := fun hf => hdisj p (Finmap.mem_of_lookup_eq_some hlp) hf
    let rp1 := Function.update rp nextField nxtW
    let o1 := owned.insert p rp1
    have hd1 : o1.Disjoint frame := rows_disjoint_insert_left hdisj hpNotF
    cases hsuf : suf with
    | nil =>
        let oE := o1.erase x
        have hst3 : (Step.ifEq rP rD
            (.ifEq rN rNull .skip (.write rN prevField rN))
            (.seq (.write rP nextField rN) (.ifEq rN rNull .skip (.write rN prevField rP)))).exec
            ⟨reg2, owned ∪ frame⟩ = some ⟨reg2, o1 ∪ frame⟩ := by
          apply Step.exec_ifEq_false (by change reg2 rP ≠ reg2 rD; rw [hr2P, hr2D, hprvP]; exact fun h => hpNeX (Word.ptr.inj h))
          refine Step.exec_seq (by
            simpa [hr2N, rp1, o1, rows_insert_union hpNotF] using
              Step.exec_write rP nextField rN (s := ⟨reg2, owned ∪ frame⟩) (by change reg2 rP = .ptr p; rw [hr2P, hprvP]) (lookup_union_owned hlp)) ?_
          exact Step.exec_ifEq_true (by simp [hr2N, hr2Null, nxtW, hsuf, optPtr]) (Step.exec_skip _)
        have hxMem1 : x ∈ o1 ∪ frame := Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_of_lookup_eq_some hlx))))
        have hst4 : (Step.free rD).exec ⟨reg2, o1 ∪ frame⟩ = some ⟨reg2, oE ∪ frame⟩ := by
          simpa [oE, rows_erase_union hxNotF] using Step.exec_free rD (s := ⟨reg2, o1 ∪ frame⟩) hr2D hxMem1
        have hkeysE : oE.keys = owned.keys.erase x := by
          ext a; simp only [oE, o1, Finmap.keys_erase, Finset.mem_erase, Finmap.mem_keys, Finmap.mem_insert]
          exact ⟨fun ⟨hax, hm⟩ => ⟨hax, hm.elim (fun eq => eq ▸ Finmap.mem_of_lookup_eq_some hlp) id⟩,
            fun ⟨hax, hm⟩ => ⟨hax, .inr hm⟩⟩
        refine ⟨oE, ?_, rows_disjoint_erase_left hd1, hkeysE, ?_,
          fun a ha => agreeStruct_trans (agreeStruct_insert_dll hlp (by decide : nextField.val < 2) a) (agreeStruct_erase_ne ha), ?_⟩
        · have hex := Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 hst4))
          simpa [dllUnlinkFreeStep, Step.seqList, reg2, reg1, prvW, nxtW, hsuf] using hex
        · apply DLLAt.remove (hsuf ▸ hd)
          · intro p' ps' hEq
            have hpeq : p' = p ∧ ps' = ps := by
              have := hEq.symm.trans hpreEq
              exact ⟨by simpa using List.append_inj_right' this rfl, List.append_inj_left' this rfl⟩
            rcases hpeq with ⟨rfl, rfl⟩
            refine ⟨rp1, by rw [Finmap.lookup_erase_ne hpNeX]; exact Finmap.lookup_insert _,
              by simp only [rp1, Function.update_of_ne (by decide : prevField ≠ nextField), hpp], by simp [rp1, nxtW, hsuf]⟩
          · intro _ _ h; cases h
          · intro a ha r1 hr1
            have haPs : a ∈ ps := by simpa [ps] using ha
            have h1 := List.nodup_append.mp hnd
            have h2 := List.nodup_append.mp h1.1
            have h3 := List.nodup_append.mp (hpreEq ▸ h2.1)
            have hneP : a ≠ p := fun eq => h3.2.2 a haPs p (by simp) eq
            have hneX : a ≠ x := fun eq => h2.2.2 a (by rw [hpreEq]; simp [haPs]) x (by simp) eq
            refine ⟨r1, ?_, rfl, rfl⟩
            rw [Finmap.lookup_erase_ne hneX, Finmap.lookup_insert_of_ne _ hneP]; exact hr1
          · intro a ha; simp at ha
        · intro a hax hap _
          rw [Finmap.lookup_erase_ne hax, Finmap.lookup_insert_of_ne _ (hap p ps hpreEq)]
    | cons s0 ss =>
        have hs0Idx : pre.length + 1 < (pre ++ [x] ++ suf).length := by rw [hsuf]; simp
        obtain ⟨rs0, hls0, _, hns0⟩ := hd (pre.length + 1) hs0Idx
        have hs0Get : (pre ++ [x] ++ suf)[pre.length + 1]'hs0Idx = s0 := by
          have h1 : (pre ++ [x] ++ suf)[pre.length + 1]? = some s0 := by
            rw [List.getElem?_append_right (by simp), hsuf]; simp
          exact Option.some.inj ((List.getElem?_eq_getElem hs0Idx).symm.trans h1)
        rw [hs0Get] at hls0
        have hns0Eq : (pre ++ [x] ++ suf)[pre.length + 1 + 1]? = ss.head? := by
          rw [List.getElem?_append_right (by simp), hsuf]
          have : pre.length + 1 + 1 - (pre ++ [x]).length = 1 := by simp
          rw [this]; simp [List.head?_eq_getElem?]
        rw [hns0Eq] at hns0
        have hs0NeX : s0 ≠ x := by
          intro eq; subst eq; rw [hsuf] at hnd
          exact (List.nodup_append.mp hnd).2.2 s0 (by simp) s0 (by simp) rfl
        have hs0NeP : s0 ≠ p := by
          intro eq; rw [hsuf] at hnd
          exact (List.nodup_append.mp hnd).2.2 p (by rw [hpreEq]; simp) s0 (by simp) eq.symm
        have hs0NotF : s0 ∉ frame := fun hf => hdisj s0 (Finmap.mem_of_lookup_eq_some hls0) hf
        have hlkS1 : o1.lookup s0 = some rs0 := by rw [Finmap.lookup_insert_of_ne _ hs0NeP]; exact hls0
        let rs0' := Function.update rs0 prevField (.ptr p)
        let o2 := o1.insert s0 rs0'
        let oE := o2.erase x
        have hd2 : o2.Disjoint frame := rows_disjoint_insert_left hd1 hs0NotF
        have hst3 : (Step.ifEq rP rD
            (.ifEq rN rNull .skip (.write rN prevField rN))
            (.seq (.write rP nextField rN) (.ifEq rN rNull .skip (.write rN prevField rP)))).exec
            ⟨reg2, owned ∪ frame⟩ = some ⟨reg2, o2 ∪ frame⟩ := by
          apply Step.exec_ifEq_false (by change reg2 rP ≠ reg2 rD; rw [hr2P, hr2D, hprvP]; exact fun h => hpNeX (Word.ptr.inj h))
          refine Step.exec_seq (by
            simpa [hr2N, rp1, o1, rows_insert_union hpNotF] using
              Step.exec_write rP nextField rN (s := ⟨reg2, owned ∪ frame⟩) (by change reg2 rP = .ptr p; rw [hr2P, hprvP]) (lookup_union_owned hlp)) ?_
          apply Step.exec_ifEq_false (by simp [hr2N, hr2Null, nxtW, hsuf, optPtr])
          simpa [hr2P, hprvP, rs0', o2, rows_insert_union hs0NotF] using
            Step.exec_write rN prevField rP (s := ⟨reg2, o1 ∪ frame⟩) (by simp [hr2N, nxtW, hsuf, optPtr])
              (lookup_union_owned hlkS1)
        have hxMem2 : x ∈ o2 ∪ frame := Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr
          (Finmap.mem_insert.mpr (.inr (Finmap.mem_of_lookup_eq_some hlx))))))
        have hst4 : (Step.free rD).exec ⟨reg2, o2 ∪ frame⟩ = some ⟨reg2, oE ∪ frame⟩ := by
          simpa [oE, rows_erase_union hxNotF] using Step.exec_free rD (s := ⟨reg2, o2 ∪ frame⟩) hr2D hxMem2
        have hkeysE : oE.keys = owned.keys.erase x := by
          ext a; simp only [oE, o2, o1, Finmap.keys_erase, Finset.mem_erase, Finmap.mem_keys, Finmap.mem_insert]
          exact ⟨fun ⟨hax, hm⟩ => ⟨hax, hm.elim (fun eq => eq ▸ Finmap.mem_of_lookup_eq_some hls0)
              (fun hm2 => hm2.elim (fun eq => eq ▸ Finmap.mem_of_lookup_eq_some hlp) id)⟩,
            fun ⟨hax, hm⟩ => ⟨hax, .inr (.inr hm)⟩⟩
        have hagE : ∀ a, a ≠ x → AgreeStruct owned oE a := fun a ha =>
          agreeStruct_trans (agreeStruct_trans (agreeStruct_insert_dll hlp (by decide : nextField.val < 2) a)
            (agreeStruct_insert_dll hlkS1 (by decide : prevField.val < 2) a)) (agreeStruct_erase_ne ha)
        refine ⟨oE, ?_, rows_disjoint_erase_left hd2, hkeysE, ?_, hagE, ?_⟩
        · have hex := Step.exec_seq hst1 (Step.exec_seq hst2 (Step.exec_seq hst3 hst4))
          simpa [dllUnlinkFreeStep, Step.seqList, reg2, reg1, prvW, nxtW, hsuf] using hex
        · apply DLLAt.remove (hsuf ▸ hd)
          · intro p' ps' hEq
            have hpeq : p' = p ∧ ps' = ps := by
              have := hEq.symm.trans hpreEq
              exact ⟨by simpa using List.append_inj_right' this rfl, List.append_inj_left' this rfl⟩
            rcases hpeq with ⟨rfl, rfl⟩
            refine ⟨rp1, by rw [Finmap.lookup_erase_ne hpNeX, Finmap.lookup_insert_of_ne _ hs0NeP.symm]; exact Finmap.lookup_insert _,
              by simp only [rp1, Function.update_of_ne (by decide : prevField ≠ nextField), hpp], by simp [rp1, nxtW, hsuf]⟩
          · intro s' ss' hEq; cases hEq
            refine ⟨rs0', by rw [Finmap.lookup_erase_ne hs0NeX]; exact Finmap.lookup_insert _,
              by simp [rs0', hpreNil, hlastSome, optPtr],
              by simp only [rs0', Function.update_of_ne (by decide : nextField ≠ prevField), hns0]⟩
          · intro a ha r1 hr1
            have haPs : a ∈ ps := by simpa [ps] using ha
            rw [hsuf] at hnd
            have h1 := List.nodup_append.mp hnd
            have h2 := List.nodup_append.mp h1.1
            have h3 := List.nodup_append.mp (hpreEq ▸ h2.1)
            have hneP : a ≠ p := fun eq => h3.2.2 a haPs p (by simp) eq
            have hneX : a ≠ x := fun eq => h2.2.2 a (by rw [hpreEq]; simp [haPs]) x (by simp) eq
            have hneS : a ≠ s0 := fun eq => h1.2.2 a (by rw [hpreEq]; simp [haPs]) s0 (by simp) eq
            refine ⟨r1, ?_, rfl, rfl⟩
            rw [Finmap.lookup_erase_ne hneX, Finmap.lookup_insert_of_ne _ hneS,
              Finmap.lookup_insert_of_ne _ hneP]; exact hr1
          · intro a ha r1 hr1
            have haSS : a ∈ ss := by simpa using ha
            rw [hsuf] at hnd
            have h1 := List.nodup_append.mp hnd
            have h2 := List.nodup_cons.mp h1.2.1
            have hneS : a ≠ s0 := fun eq => h2.1 (eq ▸ haSS)
            have hneX : a ≠ x := fun eq => h1.2.2 x (by simp) a (by simp [haSS]) eq.symm
            have hneP : a ≠ p := fun eq => h1.2.2 p (by rw [hpreEq]; simp) a (by simp [haSS]) eq.symm
            refine ⟨r1, ?_, rfl, rfl⟩
            rw [Finmap.lookup_erase_ne hneX, Finmap.lookup_insert_of_ne _ hneS,
              Finmap.lookup_insert_of_ne _ hneP]; exact hr1
        · intro a hax hap has
          rw [Finmap.lookup_erase_ne hax, Finmap.lookup_insert_of_ne _ (has s0 ss rfl),
            Finmap.lookup_insert_of_ne _ (hap p ps hpreEq)]

/-! #### Structural Permutation, Reparenting, and Ordering Helpers -/

theorem perm_flatten_map_append {α β : Type*} (xs : List α) (f g : α → List β) :
    (xs.map (fun x => f x ++ g x)).flatten.Perm ((xs.map f).flatten ++ (xs.map g).flatten) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.flatten_cons]
      refine (ih.append_left (f x ++ g x)).trans ?_
      rw [List.append_assoc, List.append_assoc]
      refine List.Perm.append_left (f x) ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.perm_append_comm (l₁ := g x)).append_right _

theorem perm_flatten_map_flatMap {α β γ : Type*} (ds : List α) (cs : List β) (f : α → β → List γ) :
    (ds.map (fun d => cs.flatMap (f d))).flatten.Perm
      (cs.flatMap (fun c => (ds.map (fun d => f d c)).flatten)) := by
  induction cs with
  | nil =>
      induction ds with
      | nil => simp
      | cons _ _ _ => simp
  | cons c cs ih =>
      simp only [List.flatMap_cons]
      exact (perm_flatten_map_append ds (fun d => f d c) (fun d => cs.flatMap (f d))).trans
        (ih.append_left _)

theorem perm_flatten_map_ite_eq {β : Type*} (H k : ℕ) (hk : k ≤ H) (f : ℕ → List β) (extra : List β) :
    ((List.range (H + 1)).map (fun d => if d = k then extra ++ f d else f d)).flatten.Perm
      (extra ++ ((List.range (H + 1)).map f).flatten) := by
  have h1 := perm_flatten_map_append (List.range (H + 1)) (fun d => if d = k then extra else []) f
  have heq : (List.range (H + 1)).map (fun d => if d = k then extra ++ f d else f d) =
      (List.range (H + 1)).map (fun d => (if d = k then extra else []) ++ f d) := by
    apply List.map_congr_left; intro d _; split_ifs <;> simp
  rw [heq]
  refine h1.trans (List.Perm.append_right _ ?_)
  have hsp : List.range (H + 1) = List.range k ++ [k] ++ (List.range (H - k)).map ((k + 1) + ·) := by
    have hA : H + 1 = k + 1 + (H - k) := by omega
    rw [hA, List.range_add, List.range_succ]
  rw [hsp, List.map_append, List.map_append, List.flatten_append, List.flatten_append]
  have hL : ((List.range k).map (fun d => if d = k then extra else [])).flatten = [] := by
    rw [List.flatten_eq_nil_iff]; intro l hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    have : d < k := List.mem_range.mp hd
    simp [show d ≠ k by omega]
  have hR : (((List.range (H - k)).map ((k + 1) + ·)).map (fun d => if d = k then extra else [])).flatten = [] := by
    rw [List.flatten_eq_nil_iff]; intro l hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hd
    simp [show k + 1 + j ≠ k by omega]
  rw [hL, hR]; simp

theorem interleavePrefix_perm {α : Type*} : ∀ (cs : List (List α)) (its : List α),
    cs.length = its.length → (interleavePrefix cs its).Perm (its ++ cs.flatten)
  | [], [], _ => by simp [interleavePrefix]
  | c :: cs, it :: its, h => by
      simp only [interleavePrefix, List.flatten_cons]
      have ih := interleavePrefix_perm cs its (by simpa using h)
      refine (ih.append_left (c ++ [it])).trans ?_
      have h1 : ((c ++ [it]) ++ (its ++ cs.flatten)).Perm (([it] ++ c) ++ (its ++ cs.flatten)) :=
        (List.perm_append_comm (l₁ := c) (l₂ := [it])).append_right _
      refine h1.trans ?_
      simp only [List.cons_append]
      refine List.Perm.cons it ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.perm_append_comm (l₁ := c) (l₂ := its)).append_right _
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem interleaveSuffix_perm {α : Type*} : ∀ (its : List α) (cs : List (List α)),
    cs.length = its.length → (interleaveSuffix its cs).Perm (its ++ cs.flatten)
  | [], [], _ => by simp [interleaveSuffix]
  | it :: its, c :: cs, h => by
      simp only [interleaveSuffix, List.flatten_cons, List.cons_append]
      have ih := interleaveSuffix_perm its cs (by simpa using h)
      refine (ih.append_left (it :: c)).trans ?_
      simp only [List.cons_append]
      refine List.Perm.cons it ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.perm_append_comm (l₁ := c) (l₂ := its)).append_right _
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem interleave_perm {α : Type*} : ∀ (cs : List (List α)) (its : List α),
    cs.length = its.length + 1 → (interleave cs its).Perm (its ++ cs.flatten)
  | [c], [], _ => by simp [interleave]
  | c :: cs, it :: its, h => by
      simp only [interleave, List.flatten_cons]
      have ih := interleave_perm cs its (by simpa using h)
      refine (ih.append_left (c ++ [it])).trans ?_
      have h1 : ((c ++ [it]) ++ (its ++ cs.flatten)).Perm (([it] ++ c) ++ (its ++ cs.flatten)) :=
        (List.perm_append_comm (l₁ := c) (l₂ := [it])).append_right _
      refine h1.trans ?_
      simp only [List.cons_append]
      refine List.Perm.cons it ?_
      rw [← List.append_assoc, ← List.append_assoc]
      exact (List.perm_append_comm (l₁ := c) (l₂ := its)).append_right _
  | [], _, h => by simp at h
  | _ :: _ :: _, [], h => by simp at h

theorem NTree.range_levelAt_eq_allNodeAddrs {h H : ℕ} (c : NTree h) (hle : h ≤ H) :
    ((List.range (H + 1)).map (fun d => c.levelAt d)).flatten = c.allNodeAddrs := by
  have hsplit : List.range (H + 1) = List.range (h + 1) ++ (List.range (H - h)).map ((h + 1) + ·) := by
    have : H + 1 = (h + 1) + (H - h) := by omega
    rw [this, List.range_add]
  rw [hsplit, List.map_append, List.flatten_append]
  have hnil : (((List.range (H - h)).map ((h + 1) + ·)).map (fun d => c.levelAt d)).flatten = [] := by
    rw [List.flatten_eq_nil_iff]
    intro l hl
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd
    exact c.levelAt_gt (by omega)
  rw [hnil, List.append_nil]; rfl

theorem NTree.allAddrs_leaf_perm (t : NTree 0) :
    t.allAddrs.Perm (t.addr :: t.items.map Item.addr) := by
  have h : t.allAddrs = t.items.map Item.addr ++ [t.addr] := by
    change t.items.map Item.addr ++ ((List.range 1).map (fun d => NTree.levelAt d t)).flatten = _
    simp [NTree.levelAt]
  rw [h]
  exact List.perm_append_comm

theorem NTree.allAddrs_branch_perm {h : ℕ} (t : NTree (h + 1)) :
    t.allAddrs.Perm (t.addr :: t.items.map Item.addr ++ t.children.flatMap NTree.allAddrs) := by
  have hI : t.allItemAddrs.Perm (t.items.map Item.addr ++ t.children.flatMap NTree.allItemAddrs) := by
    have h1 := (interleave_perm (t.children.map NTree.inOrder) t.items (by simp [t.hlen])).map Item.addr
    have hmap : (List.map (List.map Item.addr ∘ NTree.inOrder) t.children).flatten =
        t.children.flatMap NTree.allItemAddrs := by
      rw [List.flatMap_def]; rfl
    simpa [NTree.allItemAddrs, NTree.inOrder, List.map_append, List.map_flatten, hmap] using h1
  have hN : t.allNodeAddrs.Perm (t.addr :: t.children.flatMap NTree.allNodeAddrs) := by
    have hr : List.range (h + 1 + 1) = List.range (h + 1) ++ [h + 1] := List.range_succ
    have h0 : t.allNodeAddrs =
        ((List.range (h + 1)).map (fun d => t.children.flatMap (NTree.levelAt d))).flatten ++ [t.addr] := by
      simp only [NTree.allNodeAddrs, NTree.nodeLevels, hr, List.map_append, List.flatten_append,
        List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      congr 1
      · congr 1
        apply List.map_congr_left
        intro d hd
        have hlt : d < h + 1 := List.mem_range.mp hd
        have hne : d ≠ h + 1 := by omega
        simp [NTree.levelAt, hne]
      · simp [NTree.levelAt]
    rw [h0]
    refine List.perm_append_comm.trans ?_
    simp only [List.singleton_append]
    refine List.Perm.cons t.addr ?_
    exact perm_flatten_map_flatMap (List.range (h + 1)) t.children (fun d c => c.levelAt d)
  have hflat : (t.children.flatMap NTree.allItemAddrs ++ t.children.flatMap NTree.allNodeAddrs).Perm
      (t.children.flatMap NTree.allAddrs) := by
    induction t.children with
    | nil => simp
    | cons c cs ih =>
        simp only [List.flatMap_cons, NTree.allAddrs]
        rw [List.perm_iff_count]; intro x
        have hx := List.perm_iff_count.mp ih x
        simp only [List.count_append] at hx ⊢; omega
  refine (hI.append hN).trans ?_
  rw [List.perm_iff_count]; intro x
  have hx := List.perm_iff_count.mp hflat x
  simp only [List.count_append, List.count_cons] at hx ⊢; omega

/-- All addresses owned by a zipper context `ctx : NPath h H` (outside its hole). -/
def NPath.ctxAddrs {h H : ℕ} (ctx : NPath h H) : List ℕ :=
  ctx.leftInOrder.map Item.addr ++ ctx.rightInOrder.map Item.addr ++
  ((List.range (H + 1)).map (fun d => if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d)).flatten

theorem NPath.mem_ctxAddrs_iff {h H : ℕ} (ctx : NPath h H) (a : ℕ) :
    a ∈ ctx.ctxAddrs ↔
      a ∈ ctx.leftInOrder.map Item.addr ∨ a ∈ ctx.rightInOrder.map Item.addr ∨
      (∃ d ≤ h, a ∈ ctx.leftLevel d ∨ a ∈ ctx.rightLevel d) ∨
      (∃ d, h < d ∧ d ≤ H ∧ a ∈ ctx.upperLevel d) := by
  simp only [NPath.ctxAddrs, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ((hL | hR) | ⟨l, ⟨d, hd, rfl⟩, ha⟩)
    · exact .inl hL
    · exact .inr (.inl hR)
    · by_cases hle : d ≤ h
      · simp only [hle, ↓reduceIte, List.mem_append] at ha
        exact .inr (.inr (.inl ⟨d, hle, ha⟩))
      · simp only [hle, ↓reduceIte] at ha
        exact .inr (.inr (.inr ⟨d, by omega, by omega, ha⟩))
  · rintro (hL | hR | ⟨d, hd, ha⟩ | ⟨d, hgt, hle, ha⟩)
    · exact .inl (.inl hL)
    · exact .inl (.inr hR)
    · have hH := ctx.height_le
      right
      refine ⟨ctx.leftLevel d ++ ctx.rightLevel d, ⟨d, by omega, by simp [hd]⟩, List.mem_append.mpr ha⟩
    · right
      refine ⟨ctx.upperLevel d, ⟨d, by omega, by simp [show ¬ d ≤ h by omega]⟩, ha⟩

theorem NPath.ctxAddrs_plug_perm {h H : ℕ} (ctx : NPath h H) (focus : NTree h) :
    (ctx.plug focus).allAddrs.Perm (ctx.ctxAddrs ++ focus.allAddrs) := by
  have hI : (ctx.plug focus).allItemAddrs.Perm
      ((ctx.leftInOrder.map Item.addr ++ ctx.rightInOrder.map Item.addr) ++ focus.allItemAddrs) := by
    simp only [NTree.allItemAddrs, ctx.plug_inOrder, List.map_append]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
  have hN : (ctx.plug focus).allNodeAddrs.Perm
      (((List.range (H + 1)).map (fun d => if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d)).flatten ++
        focus.allNodeAddrs) := by
    have hmap : ∀ d, (ctx.plug focus).levelAt d |>.Perm
        ((if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d) ++ focus.levelAt d) := by
      intro d
      by_cases hd : d ≤ h
      · simp only [hd, ↓reduceIte, ctx.plug_levelAt_le focus hd]
        rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
      · have hgt : h < d := by omega
        simp only [hd, ↓reduceIte, ctx.plug_levelAt_gt focus hgt, focus.levelAt_gt hgt, List.append_nil]
        exact List.Perm.refl _
    have hfl : ((List.range (H + 1)).map (fun d => (ctx.plug focus).levelAt d)).flatten.Perm
        ((List.range (H + 1)).map (fun d =>
          (if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d) ++ focus.levelAt d)).flatten := by
      have aux : ∀ ds : List ℕ, (ds.map (fun d => (ctx.plug focus).levelAt d)).flatten.Perm
          (ds.map (fun d => (if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d) ++ focus.levelAt d)).flatten := by
        intro ds; induction ds with
        | nil => simp
        | cons d ds ih => exact (hmap d).append ih
      exact aux _
    refine hfl.trans ?_
    refine (perm_flatten_map_append (List.range (H + 1)) _ (fun d => focus.levelAt d)).trans ?_
    rw [focus.range_levelAt_eq_allNodeAddrs ctx.height_le]
  refine (hI.append hN).trans ?_
  simp only [NPath.ctxAddrs, NTree.allAddrs]
  rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega

def NPath.splitItems {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) (mid : Item) : List Item :=
  ctx.leftInOrder ++ fL.inOrder ++ [mid] ++ fR.inOrder ++ ctx.rightInOrder

def NPath.splitLevel (d : ℕ) {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) : List ℕ :=
  if d ≤ h then ctx.leftLevel d ++ fL.levelAt d ++ fR.levelAt d ++ ctx.rightLevel d
  else ctx.upperLevel d

def NPath.splitNodeLevels {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) : List (List ℕ) :=
  (List.range (H + 1)).map (fun d => ctx.splitLevel d fL fR)

def NPath.splitAllAddrs {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) (mid : Item) : List ℕ :=
  (ctx.splitItems fL fR mid).map Item.addr ++ (ctx.splitNodeLevels fL fR).flatten

theorem NPath.ctxAddrs_split_perm {h H : ℕ} (ctx : NPath h H) (fL fR : NTree h) (mid : Item) :
    (ctx.splitAllAddrs fL fR mid).Perm (ctx.ctxAddrs ++ fL.allAddrs ++ [mid.addr] ++ fR.allAddrs) := by
  have hI : ((ctx.splitItems fL fR mid).map Item.addr).Perm
      ((ctx.leftInOrder.map Item.addr ++ ctx.rightInOrder.map Item.addr) ++
        (fL.allItemAddrs ++ [mid.addr] ++ fR.allItemAddrs)) := by
    simp only [NPath.splitItems, NTree.allItemAddrs, List.map_append, List.map_singleton]
    rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
  have hN : ((ctx.splitNodeLevels fL fR).flatten).Perm
      (((List.range (H + 1)).map (fun d => if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d)).flatten ++
        (fL.allNodeAddrs ++ fR.allNodeAddrs)) := by
    have hmap : ∀ d, (ctx.splitLevel d fL fR).Perm
        ((if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d) ++
          (fL.levelAt d ++ fR.levelAt d)) := by
      intro d
      by_cases hd : d ≤ h
      · simp only [NPath.splitLevel, hd, ↓reduceIte]
        rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
      · have hgt : h < d := by omega
        simp only [NPath.splitLevel, hd, ↓reduceIte, fL.levelAt_gt hgt, fR.levelAt_gt hgt, List.append_nil]
        exact List.Perm.refl _
    have hfl : ((List.range (H + 1)).map (fun d => ctx.splitLevel d fL fR)).flatten.Perm
        ((List.range (H + 1)).map (fun d =>
          (if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d) ++
          (fL.levelAt d ++ fR.levelAt d))).flatten := by
      have aux : ∀ ds : List ℕ, (ds.map (fun d => ctx.splitLevel d fL fR)).flatten.Perm
          (ds.map (fun d => (if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d) ++
            (fL.levelAt d ++ fR.levelAt d))).flatten := by
        intro ds; induction ds with
        | nil => simp
        | cons d ds ih => exact (hmap d).append ih
      exact aux _
    refine hfl.trans ?_
    refine (perm_flatten_map_append (List.range (H + 1)) _ (fun d => fL.levelAt d ++ fR.levelAt d)).trans ?_
    refine List.Perm.append_left _ ?_
    refine (perm_flatten_map_append (List.range (H + 1)) (fun d => fL.levelAt d) (fun d => fR.levelAt d)).trans ?_
    rw [fL.range_levelAt_eq_allNodeAddrs ctx.height_le, fR.range_levelAt_eq_allNodeAddrs ctx.height_le]
  refine (hI.append hN).trans ?_
  simp only [NPath.ctxAddrs, NTree.allAddrs]
  rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega

theorem NPath.ctxAddrs_up_perm {h H : ℕ} (addr : ℕ)
    (lIts rIts : List Item) (lCs rCs : List (NTree h))
    (hlenL : lCs.length = lIts.length) (hlenR : rCs.length = rIts.length)
    (hlo : 1 ≤ lIts.length + rIts.length) (hhi : lIts.length + rIts.length ≤ 3)
    (outer : NPath (h + 1) H) :
    (NPath.up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer).ctxAddrs.Perm
      (outer.ctxAddrs ++ [addr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
        lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs) := by
  let ctx := NPath.up addr lIts rIts lCs rCs hlenL hlenR hlo hhi outer
  have hH : h + 1 ≤ H := outer.height_le
  have hI : (ctx.leftInOrder.map Item.addr ++ ctx.rightInOrder.map Item.addr).Perm
      ((outer.leftInOrder.map Item.addr ++ outer.rightInOrder.map Item.addr) ++
        (lIts.map Item.addr ++ rIts.map Item.addr ++ lCs.flatMap NTree.allItemAddrs ++ rCs.flatMap NTree.allItemAddrs)) := by
    have hL : (interleavePrefix (lCs.map NTree.inOrder) lIts |>.map Item.addr).Perm
        (lIts.map Item.addr ++ lCs.flatMap NTree.allItemAddrs) := by
      have hm : (List.map (List.map Item.addr ∘ NTree.inOrder) lCs).flatten = lCs.flatMap NTree.allItemAddrs := by
        rw [List.flatMap_def]; rfl
      simpa [NTree.allItemAddrs, List.map_append, List.map_flatten, hm] using
        (interleavePrefix_perm (lCs.map NTree.inOrder) lIts (by simp [hlenL])).map Item.addr
    have hR : (interleaveSuffix rIts (rCs.map NTree.inOrder) |>.map Item.addr).Perm
        (rIts.map Item.addr ++ rCs.flatMap NTree.allItemAddrs) := by
      have hm : (List.map (List.map Item.addr ∘ NTree.inOrder) rCs).flatten = rCs.flatMap NTree.allItemAddrs := by
        rw [List.flatMap_def]; rfl
      simpa [NTree.allItemAddrs, List.map_append, List.map_flatten, hm] using
        (interleaveSuffix_perm rIts (rCs.map NTree.inOrder) (by simp [hlenR])).map Item.addr
    simp only [ctx, NPath.leftInOrder, NPath.rightInOrder, List.map_append]
    refine ((hL.append_left (outer.leftInOrder.map Item.addr)).append
      (hR.append_right (outer.rightInOrder.map Item.addr))).trans ?_
    rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
  let outN := fun d => if d ≤ h + 1 then outer.leftLevel d ++ outer.rightLevel d else outer.upperLevel d
  have hN : (((List.range (H + 1)).map (fun d => if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d)).flatten).Perm
      ([addr] ++ ((List.range (H + 1)).map outN).flatten ++
        (lCs.flatMap NTree.allNodeAddrs ++ rCs.flatMap NTree.allNodeAddrs)) := by
    have hmap : ∀ d, (if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d).Perm
        ((if d = h + 1 then [addr] ++ outN d else outN d) ++
          (lCs.flatMap (NTree.levelAt d) ++ rCs.flatMap (NTree.levelAt d))) := by
      intro d
      by_cases hle : d ≤ h
      · have hle1 : d ≤ h + 1 := by omega
        have hne1 : d ≠ h + 1 := by omega
        simp only [ctx, outN, hle, hle1, hne1, ↓reduceIte, NPath.leftLevel, NPath.rightLevel]
        rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
      · have hlNil : lCs.flatMap (NTree.levelAt d) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro c _; exact c.levelAt_gt (by omega)
        have hrNil : rCs.flatMap (NTree.levelAt d) = [] := by
          rw [List.flatMap_eq_nil_iff]; intro c _; exact c.levelAt_gt (by omega)
        by_cases heq : d = h + 1
        · subst d
          simp only [ctx, outN, hle, ↓reduceIte, le_rfl, NPath.upperLevel, hlNil, hrNil, List.append_nil]
          rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
        · have hnle1 : ¬ d ≤ h + 1 := by omega
          simp only [ctx, outN, hle, heq, hnle1, ↓reduceIte, NPath.upperLevel, hlNil, hrNil, List.append_nil]
          exact List.Perm.refl _
    have hfl : ((List.range (H + 1)).map (fun d => if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d)).flatten.Perm
        ((List.range (H + 1)).map (fun d => (if d = h + 1 then [addr] ++ outN d else outN d) ++
          (lCs.flatMap (NTree.levelAt d) ++ rCs.flatMap (NTree.levelAt d)))).flatten := by
      have aux : ∀ ds : List ℕ, (ds.map (fun d => if d ≤ h then ctx.leftLevel d ++ ctx.rightLevel d else ctx.upperLevel d)).flatten.Perm
          (ds.map (fun d => (if d = h + 1 then [addr] ++ outN d else outN d) ++
            (lCs.flatMap (NTree.levelAt d) ++ rCs.flatMap (NTree.levelAt d)))).flatten := by
        intro ds; induction ds with
        | nil => simp
        | cons d ds ih => exact (hmap d).append ih
      exact aux _
    refine hfl.trans ?_
    refine (perm_flatten_map_append (List.range (H + 1)) _ _).trans ?_
    have hLeft := perm_flatten_map_ite_eq H (h + 1) hH outN [addr]
    have hRight : ((List.range (H + 1)).map (fun d => lCs.flatMap (NTree.levelAt d) ++ rCs.flatMap (NTree.levelAt d))).flatten.Perm
        (lCs.flatMap NTree.allNodeAddrs ++ rCs.flatMap NTree.allNodeAddrs) := by
      refine (perm_flatten_map_append (List.range (H + 1)) _ _).trans ?_
      have hL := perm_flatten_map_flatMap (List.range (H + 1)) lCs (fun d c => c.levelAt d)
      have hR := perm_flatten_map_flatMap (List.range (H + 1)) rCs (fun d c => c.levelAt d)
      have hLeq : lCs.flatMap (fun c => ((List.range (H + 1)).map (fun d => c.levelAt d)).flatten) =
          lCs.flatMap NTree.allNodeAddrs := by
        apply List.flatMap_congr; intro c _; exact c.range_levelAt_eq_allNodeAddrs (by omega)
      have hReq : rCs.flatMap (fun c => ((List.range (H + 1)).map (fun d => c.levelAt d)).flatten) =
          rCs.flatMap NTree.allNodeAddrs := by
        apply List.flatMap_congr; intro c _; exact c.range_levelAt_eq_allNodeAddrs (by omega)
      rw [hLeq] at hL; rw [hReq] at hR
      exact hL.append hR
    exact hLeft.append hRight
  have hflatPair : ∀ cs : List (NTree h),
      (cs.flatMap NTree.allItemAddrs ++ cs.flatMap NTree.allNodeAddrs).Perm (cs.flatMap NTree.allAddrs) := by
    intro cs; induction cs with
    | nil => simp
    | cons c cs ih =>
        simp only [List.flatMap_cons, NTree.allAddrs]
        rw [List.perm_iff_count]; intro x
        have hx := List.perm_iff_count.mp ih x
        simp only [List.count_append] at hx ⊢; omega
  refine (hI.append hN).trans ?_
  rw [List.perm_iff_count]; intro x
  have hxL := List.perm_iff_count.mp (hflatPair lCs) x
  have hxR := List.perm_iff_count.mp (hflatPair rCs) x
  change List.count x
      (((outer.leftInOrder.map Item.addr ++ outer.rightInOrder.map Item.addr) ++
        (lIts.map Item.addr ++ rIts.map Item.addr ++ lCs.flatMap NTree.allItemAddrs ++ rCs.flatMap NTree.allItemAddrs)) ++
      ([addr] ++ ((List.range (H + 1)).map outN).flatten ++
        (lCs.flatMap NTree.allNodeAddrs ++ rCs.flatMap NTree.allNodeAddrs))) =
    List.count x
      (((outer.leftInOrder.map Item.addr ++ outer.rightInOrder.map Item.addr) ++
        ((List.range (H + 1)).map outN).flatten) ++
        [addr] ++ lIts.map Item.addr ++ rIts.map Item.addr ++
        lCs.flatMap NTree.allAddrs ++ rCs.flatMap NTree.allAddrs)
  simp only [List.count_append] at hxL hxR ⊢; omega

theorem DLLAt.congr_insert_struct {owned : Rows} {L : List ℕ} {a : ℕ} {r : Record} {f : Fields} {w : Word}
    (hd : DLLAt owned L) (hl : owned.lookup a = some r) (hf : 2 ≤ f.val) :
    DLLAt (owned.insert a (Function.update r f w)) L := by
  refine hd.congr ?_
  intro x _ rx hrx
  by_cases eq : x = a
  · subst eq
    have hreq : rx = r := Option.some.inj (hrx.symm.trans hl)
    subst rx
    refine ⟨Function.update r f w, Finmap.lookup_insert _, ?_, ?_⟩
    · exact Function.update_of_ne (show prevField ≠ f from fun e => by subst e; simp [prevField] at hf) w r
    · exact Function.update_of_ne (show nextField ≠ f from fun e => by subst e; simp [nextField] at hf) w r
  · exact ⟨rx, by rw [Finmap.lookup_insert_of_ne _ eq]; exact hrx, rfl, rfl⟩

theorem DLLAt.congr_insert_fresh {owned : Rows} {L : List ℕ} {a : ℕ} {r : Record}
    (hd : DLLAt owned L) (hnot : a ∉ L) :
    DLLAt (owned.insert a r) L := by
  refine hd.congr ?_
  intro x hx rx hrx
  have hne : x ≠ a := fun eq => hnot (eq ▸ hx)
  exact ⟨rx, by rw [Finmap.lookup_insert_of_ne _ hne]; exact hrx, rfl, rfl⟩

theorem DLLAt.congr_erase_notMem {owned : Rows} {L : List ℕ} {a : ℕ}
    (hd : DLLAt owned L) (hnot : a ∉ L) :
    DLLAt (owned.erase a) L := by
  refine hd.congr ?_
  intro x hx rx hrx
  have hne : x ≠ a := fun eq => hnot (eq ▸ hx)
  exact ⟨rx, by rw [Finmap.lookup_erase_ne hne]; exact hrx, rfl, rfl⟩

theorem ItemStored.reparent {owned : Rows} {oldHost newHost : ℕ} {it : Item} {r : Record}
    (hs : ItemStored owned oldHost it) (hl : owned.lookup it.addr = some r) :
    ItemStored (owned.insert it.addr (Function.update r parentField (.ptr newHost))) newHost it := by
  obtain ⟨r0, hl0, _, hc0, hc1, hc2, hc3, hlo, hhi, hpay⟩ := hs
  have hreq : r0 = r := Option.some.inj (hl0.symm.trans hl)
  subst r0
  refine ⟨Function.update r parentField (.ptr newHost), Finmap.lookup_insert _,
    Function.update_self .., ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Function.update_of_ne (by decide : child0Field ≠ parentField)] using hc0
  · simpa [Function.update_of_ne (by decide : child1Field ≠ parentField)] using hc1
  · simpa [Function.update_of_ne (by decide : child2Field ≠ parentField)] using hc2
  · simpa [Function.update_of_ne (by decide : child3Field ≠ parentField)] using hc3
  · simpa [Function.update_of_ne (by decide : lowField ≠ parentField)] using hlo
  · simpa [Function.update_of_ne (by decide : highField ≠ parentField)] using hhi
  · simpa [Function.update_of_ne (by decide : payloadField ≠ parentField)] using hpay

theorem NTree.NodesStored.reparent {owned : Rows} : ∀ {h : ℕ} {oldPar newPar : ℕ} {c : NTree h} {r : Record},
    c.NodesStored owned oldPar → c.allAddrs.Nodup → owned.lookup c.rootAddr = some r →
    c.NodesStored (owned.insert c.rootAddr (Function.update r parentField (.ptr newPar))) newPar
  | 0, _, newPar, c, r, hs, hnd, hl => by
      obtain ⟨⟨r0, hl0, _, hc0, hc1, hc2, hc3, hi0, hi1, hi2⟩, hits⟩ := hs
      have hreq : r0 = r := Option.some.inj (hl0.symm.trans hl)
      subst r0
      have hnd' := (c.allAddrs_leaf_perm.nodup_iff).mp hnd
      have hnotI : c.addr ∉ c.items.map Item.addr := (List.nodup_cons.mp hnd').1
      refine ⟨⟨Function.update r parentField (.ptr newPar), Finmap.lookup_insert _,
        Function.update_self ..,
        by simpa [Function.update_of_ne (by decide : child0Field ≠ parentField)] using hc0,
        by simpa [Function.update_of_ne (by decide : child1Field ≠ parentField)] using hc1,
        by simpa [Function.update_of_ne (by decide : child2Field ≠ parentField)] using hc2,
        by simpa [Function.update_of_ne (by decide : child3Field ≠ parentField)] using hc3,
        by simpa [Function.update_of_ne (by decide : item0Field ≠ parentField)] using hi0,
        by simpa [Function.update_of_ne (by decide : item1Field ≠ parentField)] using hi1,
        by simpa [Function.update_of_ne (by decide : item2Field ≠ parentField)] using hi2⟩, ?_⟩
      intro it hit
      have hne : it.addr ≠ c.addr := fun eq => hnotI (List.mem_map.mpr ⟨it, hit, eq⟩)
      exact (hits it hit).congr (agreeStruct_insert_ne hne)
  | _ + 1, _, newPar, c, r, hs, hnd, hl => by
      obtain ⟨⟨r0, hl0, _, hc0, hc1, hc2, hc3, hi0, hi1, hi2⟩, hits, hch⟩ := hs
      have hreq : r0 = r := Option.some.inj (hl0.symm.trans hl)
      subst r0
      have hnd' := (c.allAddrs_branch_perm.nodup_iff).mp hnd
      have hnotRest : c.addr ∉ c.items.map Item.addr ++ c.children.flatMap NTree.allAddrs :=
        (List.nodup_cons.mp (by simpa [List.cons_append] using hnd')).1
      refine ⟨⟨Function.update r parentField (.ptr newPar), Finmap.lookup_insert _,
        Function.update_self ..,
        by simpa [Function.update_of_ne (by decide : child0Field ≠ parentField)] using hc0,
        by simpa [Function.update_of_ne (by decide : child1Field ≠ parentField)] using hc1,
        by simpa [Function.update_of_ne (by decide : child2Field ≠ parentField)] using hc2,
        by simpa [Function.update_of_ne (by decide : child3Field ≠ parentField)] using hc3,
        by simpa [Function.update_of_ne (by decide : item0Field ≠ parentField)] using hi0,
        by simpa [Function.update_of_ne (by decide : item1Field ≠ parentField)] using hi1,
        by simpa [Function.update_of_ne (by decide : item2Field ≠ parentField)] using hi2⟩, ?_, ?_⟩
      · intro it hit
        have hne : it.addr ≠ c.addr := fun eq =>
          hnotRest (List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, eq⟩))
        exact (hits it hit).congr (agreeStruct_insert_ne hne)
      · intro ch hcm
        refine (hch ch hcm).congr ?_
        intro a ha
        have hne : a ≠ c.addr := fun eq =>
          hnotRest (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ch, hcm, eq ▸ ha⟩))
        exact agreeStruct_insert_ne hne

theorem pairwise_insertAfter {pre suf : List Item} {tgt newIt : Item}
    (hpw : List.Pairwise (· < ·) ((pre ++ [tgt] ++ suf).map Item.key))
    (hlt : tgt.key < newIt.key)
    (hnext : ∀ s0, suf.head? = some s0 → newIt.key < s0.key) :
    List.Pairwise (· < ·) ((pre ++ [tgt, newIt] ++ suf).map Item.key) := by
  simp only [List.map_append, List.map_cons, List.map_nil] at hpw ⊢
  rw [List.pairwise_append] at hpw ⊢
  obtain ⟨hpw1, hpwSuf, hrel1⟩ := hpw
  rw [List.pairwise_append] at hpw1
  obtain ⟨hpwPre, _, hrelPreTgt⟩ := hpw1
  refine ⟨?_, hpwSuf, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hpwPre, by simp [hlt], ?_⟩
    intro a ha b hb
    have hltT : a < tgt.key := hrelPreTgt a ha tgt.key (by simp)
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hltT
    · have rfl' : b = newIt.key := by simpa using hb'
      exact rfl' ▸ lt_trans hltT hlt
  · intro a ha b hb
    cases hsuf : suf with
    | nil => simp [hsuf] at hb
    | cons s0 ss =>
        have hnewS0 : newIt.key < s0.key := hnext s0 (by simp [hsuf])
        have hS0Le : s0.key ≤ b := by
          rw [hsuf, List.map_cons, List.mem_cons] at hb
          rcases hb with rfl | hb'
          · exact le_rfl
          · rw [hsuf, List.map_cons, List.pairwise_cons] at hpwSuf
            exact le_of_lt (hpwSuf.1 b hb')
        rcases List.mem_append.mp ha with haP | haTN
        · exact hrel1 a (List.mem_append_left _ haP) b hb
        · rcases List.mem_cons.mp haTN with rfl | haN
          · exact hrel1 tgt.key (by simp) b hb
          · have rfl' : a = newIt.key := by simpa using haN
            exact rfl' ▸ lt_of_lt_of_le hnewS0 hS0Le

theorem pairwise_insertBefore {pre suf : List Item} {tgt newIt : Item}
    (hpw : List.Pairwise (· < ·) ((pre ++ [tgt] ++ suf).map Item.key))
    (hprev : ∀ p, pre.getLast? = some p → p.key < newIt.key)
    (hlt : newIt.key < tgt.key) :
    List.Pairwise (· < ·) ((pre ++ [newIt, tgt] ++ suf).map Item.key) := by
  simp only [List.map_append, List.map_cons, List.map_nil] at hpw ⊢
  rw [List.pairwise_append] at hpw ⊢
  obtain ⟨hpw1, hpwSuf, hrel1⟩ := hpw
  rw [List.pairwise_append] at hpw1
  obtain ⟨hpwPre, _, hrelPreTgt⟩ := hpw1
  refine ⟨?_, hpwSuf, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hpwPre, by simp [hlt], ?_⟩
    intro a ha b hb
    have hltNew : a < newIt.key := by
      by_cases hnil : pre = []
      · simp [hnil] at ha
      · let p := pre.getLast hnil
        have hlast : pre.getLast? = some p := List.getLast?_eq_getLast_of_ne_nil hnil
        have hpNew : p.key < newIt.key := hprev p hlast
        have hpeq : pre = pre.dropLast ++ [p] := (List.dropLast_append_getLast hnil).symm
        rw [hpeq, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton] at ha
        rcases ha with haD | rfl
        · rw [hpeq, List.map_append, List.map_singleton, List.pairwise_append] at hpwPre
          exact lt_trans (hpwPre.2.2 a haD p.key (by simp)) hpNew
        · exact hpNew
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact hltNew
    · have rfl' : b = tgt.key := by simpa using hb'
      exact rfl' ▸ hrelPreTgt a ha tgt.key (by simp)
  · intro a ha b hb
    rcases List.mem_append.mp ha with haP | haNT
    · exact hrel1 a (List.mem_append_left _ haP) b hb
    · rcases List.mem_cons.mp haNT with rfl | haT
      · exact lt_trans hlt (hrel1 tgt.key (by simp) b hb)
      · have rfl' : a = tgt.key := by simpa using haT
        exact rfl' ▸ hrel1 tgt.key (by simp) b hb

/-! #### Section 3B: Upward Split Loop (`splitLoopRoutine`) & `insertAfter` / `insertBefore` -/

local macro "eval_upd" : tactic =>
  `(tactic| repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by decide)]))

theorem keys_insert_of_lookup {F : ℕ} {h : HeapFrame.Rows F} {a : ℕ} {r r' : Fin F → Word}
    (hl : h.lookup a = some r) : (h.insert a r').keys = h.keys := by
  ext x
  simp only [Finmap.mem_keys, Finmap.mem_insert]
  exact ⟨fun hx => hx.elim (fun eq => eq ▸ Finmap.mem_of_lookup_eq_some hl) id, .inr⟩

theorem exec_write_owned {b : Fin R} {f : Fields} {v : Fin R} {reg : Fin R → Word}
    {owned frame : Rows} {a : ℕ} {row : Record}
    (hp : reg b = .ptr a) (hl : owned.lookup a = some row) (hdisj : owned.Disjoint frame) :
    (Step.write b f v).exec ⟨reg, owned ∪ frame⟩ =
      some ⟨reg, owned.insert a (Function.update row f (reg v)) ∪ frame⟩ := by
  have hnotF : a ∉ frame := fun hf => hdisj a (Finmap.mem_of_lookup_eq_some hl) hf
  simpa [rows_insert_union hnotF] using
    Step.exec_write b f v (s := ⟨reg, owned ∪ frame⟩) hp (lookup_union_owned hl)

theorem exec_alloc_owned (d : Fin R) (reg : Fin R → Word) (owned frame : Rows)
    (hdisj : owned.Disjoint frame) :
    let a := (owned ∪ frame).keys.sup Nat.succ
    (Step.alloc (F := 10) d).exec ⟨reg, owned ∪ frame⟩ =
      some ⟨Function.update reg d (.ptr a), owned.insert a (fun _ => .nil) ∪ frame⟩ ∧
    a ∉ owned ∧ a ∉ frame ∧ (owned.insert a (fun _ => .nil)).Disjoint frame := by
  intro a
  have hfresh : a ∉ owned ∪ frame := fresh_notMem_heap (owned ∪ frame)
  have hnotO : a ∉ owned := fun h => hfresh (Finmap.mem_union.mpr (.inl h))
  have hnotF : a ∉ frame := fun h => hfresh (Finmap.mem_union.mpr (.inr h))
  refine ⟨?_, hnotO, hnotF, rows_disjoint_insert_left hdisj hnotF⟩
  simpa [a, rows_insert_union hnotF] using Step.exec_alloc (F := 10) d ⟨reg, owned ∪ frame⟩

/-- Overwrites fields `3..9` (`child0..child3`, `item0..item2`) of node `rNode` while
preserving `prevField`, `nextField`, `parentField`, and all registers. -/
def writeNodeFieldsStep (rNode rc0 rc1 rc2 rc3 ri0 ri1 ri2 : Fin R) : Step R 10 :=
  Step.seqList [
    .write rNode child0Field rc0,
    .write rNode child1Field rc1,
    .write rNode child2Field rc2,
    .write rNode child3Field rc3,
    .write rNode item0Field ri0,
    .write rNode item1Field ri1,
    .write rNode item2Field ri2
  ]

theorem writeNodeFieldsStep_exec (rNode rc0 rc1 rc2 rc3 ri0 ri1 ri2 : Fin R)
    {reg : Fin R → Word} {owned frame : Rows} {a : ℕ} {row : Record}
    (hp : reg rNode = .ptr a) (hl : owned.lookup a = some row) (hdisj : owned.Disjoint frame) :
    ∃ row' : Record,
      (writeNodeFieldsStep rNode rc0 rc1 rc2 rc3 ri0 ri1 ri2).exec ⟨reg, owned ∪ frame⟩ =
        some ⟨reg, owned.insert a row' ∪ frame⟩ ∧
      (owned.insert a row').Disjoint frame ∧
      (owned.insert a row').keys = owned.keys ∧
      row' prevField = row prevField ∧
      row' nextField = row nextField ∧
      row' parentField = row parentField ∧
      row' child0Field = reg rc0 ∧
      row' child1Field = reg rc1 ∧
      row' child2Field = reg rc2 ∧
      row' child3Field = reg rc3 ∧
      row' item0Field = reg ri0 ∧
      row' item1Field = reg ri1 ∧
      row' item2Field = reg ri2 ∧
      (∀ L, DLLAt owned L → DLLAt (owned.insert a row') L) ∧
      (∀ b, b ≠ a → AgreeStruct owned (owned.insert a row') b) := by
  have hnotF : a ∉ frame := fun hf => hdisj a (Finmap.mem_of_lookup_eq_some hl) hf
  let r1 := Function.update row child0Field (reg rc0)
  let r2 := Function.update r1 child1Field (reg rc1)
  let r3 := Function.update r2 child2Field (reg rc2)
  let r4 := Function.update r3 child3Field (reg rc3)
  let r5 := Function.update r4 item0Field (reg ri0)
  let r6 := Function.update r5 item1Field (reg ri1)
  let r7 := Function.update r6 item2Field (reg ri2)
  have hd : ∀ r, (owned.insert a r).Disjoint frame := fun _ => rows_disjoint_insert_left hdisj hnotF
  refine ⟨r7, ?_, hd r7, keys_insert_of_lookup hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ hb => agreeStruct_insert_ne hb⟩
  · refine Step.exec_seq (exec_write_owned hp hl hdisj) ?_
    refine Step.exec_seq (by
      simpa [r2, rows_insert_same] using
        exec_write_owned (b := rNode) (f := child1Field) (v := rc1) hp (Finmap.lookup_insert _) (hd r1)) ?_
    refine Step.exec_seq (by
      simpa [r3, rows_insert_same] using
        exec_write_owned (b := rNode) (f := child2Field) (v := rc2) hp (Finmap.lookup_insert _) (hd r2)) ?_
    refine Step.exec_seq (by
      simpa [r4, rows_insert_same] using
        exec_write_owned (b := rNode) (f := child3Field) (v := rc3) hp (Finmap.lookup_insert _) (hd r3)) ?_
    refine Step.exec_seq (by
      simpa [r5, rows_insert_same] using
        exec_write_owned (b := rNode) (f := item0Field) (v := ri0) hp (Finmap.lookup_insert _) (hd r4)) ?_
    refine Step.exec_seq (by
      simpa [r6, rows_insert_same] using
        exec_write_owned (b := rNode) (f := item1Field) (v := ri1) hp (Finmap.lookup_insert _) (hd r5)) ?_
    simpa [Step.seqList, r7, rows_insert_same] using
      exec_write_owned (b := rNode) (f := item2Field) (v := ri2) hp (Finmap.lookup_insert _) (hd r6)
  · simp only [r7, r6, r5, r4, r3, r2, r1,
      Function.update_of_ne (by decide : prevField ≠ item2Field),
      Function.update_of_ne (by decide : prevField ≠ item1Field),
      Function.update_of_ne (by decide : prevField ≠ item0Field),
      Function.update_of_ne (by decide : prevField ≠ child3Field),
      Function.update_of_ne (by decide : prevField ≠ child2Field),
      Function.update_of_ne (by decide : prevField ≠ child1Field),
      Function.update_of_ne (by decide : prevField ≠ child0Field)]
  · simp only [r7, r6, r5, r4, r3, r2, r1,
      Function.update_of_ne (by decide : nextField ≠ item2Field),
      Function.update_of_ne (by decide : nextField ≠ item1Field),
      Function.update_of_ne (by decide : nextField ≠ item0Field),
      Function.update_of_ne (by decide : nextField ≠ child3Field),
      Function.update_of_ne (by decide : nextField ≠ child2Field),
      Function.update_of_ne (by decide : nextField ≠ child1Field),
      Function.update_of_ne (by decide : nextField ≠ child0Field)]
  · simp only [r7, r6, r5, r4, r3, r2, r1,
      Function.update_of_ne (by decide : parentField ≠ item2Field),
      Function.update_of_ne (by decide : parentField ≠ item1Field),
      Function.update_of_ne (by decide : parentField ≠ item0Field),
      Function.update_of_ne (by decide : parentField ≠ child3Field),
      Function.update_of_ne (by decide : parentField ≠ child2Field),
      Function.update_of_ne (by decide : parentField ≠ child1Field),
      Function.update_of_ne (by decide : parentField ≠ child0Field)]
  · simp only [r7, r6, r5, r4, r3, r2, r1,
      Function.update_of_ne (by decide : child0Field ≠ item2Field),
      Function.update_of_ne (by decide : child0Field ≠ item1Field),
      Function.update_of_ne (by decide : child0Field ≠ item0Field),
      Function.update_of_ne (by decide : child0Field ≠ child3Field),
      Function.update_of_ne (by decide : child0Field ≠ child2Field),
      Function.update_of_ne (by decide : child0Field ≠ child1Field),
      Function.update_self]
  · simp only [r7, r6, r5, r4, r3, r2,
      Function.update_of_ne (by decide : child1Field ≠ item2Field),
      Function.update_of_ne (by decide : child1Field ≠ item1Field),
      Function.update_of_ne (by decide : child1Field ≠ item0Field),
      Function.update_of_ne (by decide : child1Field ≠ child3Field),
      Function.update_of_ne (by decide : child1Field ≠ child2Field),
      Function.update_self]
  · simp only [r7, r6, r5, r4, r3,
      Function.update_of_ne (by decide : child2Field ≠ item2Field),
      Function.update_of_ne (by decide : child2Field ≠ item1Field),
      Function.update_of_ne (by decide : child2Field ≠ item0Field),
      Function.update_of_ne (by decide : child2Field ≠ child3Field),
      Function.update_self]
  · simp only [r7, r6, r5, r4,
      Function.update_of_ne (by decide : child3Field ≠ item2Field),
      Function.update_of_ne (by decide : child3Field ≠ item1Field),
      Function.update_of_ne (by decide : child3Field ≠ item0Field),
      Function.update_self]
  · simp only [r7, r6, r5,
      Function.update_of_ne (by decide : item0Field ≠ item2Field),
      Function.update_of_ne (by decide : item0Field ≠ item1Field),
      Function.update_self]
  · simp only [r7, r6,
      Function.update_of_ne (by decide : item1Field ≠ item2Field),
      Function.update_self]
  · simp only [r7, Function.update_self]
  · intro L hL
    refine hL.congr ?_
    intro x _ rx hrx
    by_cases eq : x = a
    · subst eq
      have hreq : rx = row := Option.some.inj (hrx.symm.trans hl)
      subst rx
      refine ⟨r7, Finmap.lookup_insert _, ?_, ?_⟩
      · simp only [r7, r6, r5, r4, r3, r2, r1,
          Function.update_of_ne (by decide : prevField ≠ item2Field),
          Function.update_of_ne (by decide : prevField ≠ item1Field),
          Function.update_of_ne (by decide : prevField ≠ item0Field),
          Function.update_of_ne (by decide : prevField ≠ child3Field),
          Function.update_of_ne (by decide : prevField ≠ child2Field),
          Function.update_of_ne (by decide : prevField ≠ child1Field),
          Function.update_of_ne (by decide : prevField ≠ child0Field)]
      · simp only [r7, r6, r5, r4, r3, r2, r1,
          Function.update_of_ne (by decide : nextField ≠ item2Field),
          Function.update_of_ne (by decide : nextField ≠ item1Field),
          Function.update_of_ne (by decide : nextField ≠ item0Field),
          Function.update_of_ne (by decide : nextField ≠ child3Field),
          Function.update_of_ne (by decide : nextField ≠ child2Field),
          Function.update_of_ne (by decide : nextField ≠ child1Field),
          Function.update_of_ne (by decide : nextField ≠ child0Field)]
    · exact ⟨rx, by rw [Finmap.lookup_insert_of_ne _ eq]; exact hrx, rfl, rfl⟩


theorem nodup_append_mid_inj {α : Type*} {pre1 suf1 pre2 suf2 : List α} {x : α}
    (hnd : (pre1 ++ [x] ++ suf1).Nodup) (heq : pre1 ++ [x] ++ suf1 = pre2 ++ [x] ++ suf2) :
    pre1 = pre2 ∧ suf1 = suf2 := by
  induction pre1 generalizing pre2 with
  | nil =>
      cases pre2 with
      | nil => simpa using heq
      | cons b bs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          have hnd0 : (x :: suf1).Nodup := by simpa only [List.nil_append, List.singleton_append] using hnd
          exact ((List.nodup_cons.mp hnd0).1 (by rw [htail]; simp)).elim
  | cons a as ih =>
      cases pre2 with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          have hnd0 : (a :: (as ++ [a] ++ suf1)).Nodup := by simpa only [List.cons_append] using hnd
          exact ((List.nodup_cons.mp hnd0).1 (by simp)).elim
      | cons b bs =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          have hnd0 : (a :: (as ++ [x] ++ suf1)).Nodup := by simpa only [List.cons_append] using hnd
          have hnd' : (as ++ [x] ++ suf1).Nodup := (List.nodup_cons.mp hnd0).2
          obtain ⟨h1, h2⟩ := ih (pre2 := bs) hnd' (by simpa only [List.cons_append] using htail)
          exact ⟨by rw [h1], h2⟩

theorem NPath.comp_leftInOrder : ∀ {a b c : ℕ} (p : NPath a b) (q : NPath b c),
    (p.comp q).leftInOrder = q.leftInOrder ++ p.leftInOrder
  | _, _, _, .top, _ => by simp [comp, leftInOrder]
  | _, _, _, .up _ _ _ _ _ _ _ _ _ out, q => by
      simp [comp, leftInOrder, NPath.comp_leftInOrder out q, List.append_assoc]

theorem NPath.comp_rightInOrder : ∀ {a b c : ℕ} (p : NPath a b) (q : NPath b c),
    (p.comp q).rightInOrder = p.rightInOrder ++ q.rightInOrder
  | _, _, _, .top, _ => by simp [comp, rightInOrder]
  | _, _, _, .up _ _ _ _ _ _ _ _ _ out, q => by
      simp [comp, rightInOrder, NPath.comp_rightInOrder out q, List.append_assoc]

theorem interleavePrefix_append_one {α : Type*} : ∀ (cs : List (List α)) (its : List α) (c : List α) (x : α),
    cs.length = its.length →
    interleavePrefix (cs ++ [c]) (its ++ [x]) = interleavePrefix cs its ++ c ++ [x]
  | [], [], _, _, _ => by simp [interleavePrefix]
  | c0 :: cs, x0 :: its, c, x, h => by
      simp [interleavePrefix, interleavePrefix_append_one cs its c x (by simpa using h), List.append_assoc]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h


/-- Helper: reading `reg5`'s 3 item slots into `reg15..reg17`. -/
theorem readLeafItems_exec {reg : Fin R → Word} {owned frame : Rows} {leaf : NTree 0}
    {row : Record} (h5 : reg reg5 = .ptr leaf.addr) (hl : owned.lookup leaf.addr = some row)
    (hi0 : row item0Field = optPtr (leaf.items[0]?.map Item.addr))
    (hi1 : row item1Field = optPtr (leaf.items[1]?.map Item.addr))
    (hi2 : row item2Field = optPtr (leaf.items[2]?.map Item.addr)) :
    let r1 := Function.update reg reg15 (optPtr (leaf.items[0]?.map Item.addr))
    let r2 := Function.update r1 reg16 (optPtr (leaf.items[1]?.map Item.addr))
    let r3 := Function.update r2 reg17 (optPtr (leaf.items[2]?.map Item.addr))
    (Step.seqList [.read reg5 item0Field reg15, .read reg5 item1Field reg16, .read reg5 item2Field reg17]).exec
      ⟨reg, owned ∪ frame⟩ = some ⟨r3, owned ∪ frame⟩ := by
  intro r1 r2 r3
  have hlk : (owned ∪ frame).lookup leaf.addr = some row := lookup_union_owned hl
  have h1 : (Step.read reg5 item0Field reg15).exec ⟨reg, owned ∪ frame⟩ = some ⟨r1, owned ∪ frame⟩ := by
    have h := Step.exec_read reg5 item0Field reg15 (s := ⟨reg, owned ∪ frame⟩) h5 hlk
    rw [Store.put, hi0] at h; exact h
  have h2 : (Step.read reg5 item1Field reg16).exec ⟨r1, owned ∪ frame⟩ = some ⟨r2, owned ∪ frame⟩ := by
    have h := Step.exec_read reg5 item1Field reg16 (s := ⟨r1, owned ∪ frame⟩)
      (by dsimp only [r1]; eval_upd; exact h5) hlk
    rw [Store.put, hi1] at h; exact h
  have h3 : (Step.read reg5 item2Field reg17).exec ⟨r2, owned ∪ frame⟩ = some ⟨r3, owned ∪ frame⟩ := by
    have h := Step.exec_read reg5 item2Field reg17 (s := ⟨r2, owned ∪ frame⟩)
      (by dsimp only [r2, r1]; eval_upd; exact h5) hlk
    rw [Store.put, hi2] at h; exact h
  exact Step.exec_seq h1 (Step.exec_seq h2 h3)


end DCH.Unified.Merger.FingerTree24Mut
