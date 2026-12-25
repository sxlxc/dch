module

public import DCH.Opaque.Layout
public import DCH.Opaque.Counts
public import DCH.Machine.HeapFrame
import Mathlib.Tactic

/-! Each source word has a second word containing just its pointer component.
This lets the program maintain counts without a type-test instruction. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame
variable {R F : Type}

def shadow (e : Names) : Word → Word
  | .ptr i => .ptr (e i)
  | _ => .nil

def cell (s : Mem R F) (i : ℕ) (f : F) := ((s.heap.lookup i).getD (fun _ => Word.nil)) f

structure Contents (s : Mem R F) (S : Finset ℕ) (e : Names) (p : Phys R F) : Prop where
  val : ∀ d, p.reg (.val d) = word e (s.reg d)
  tag : ∀ d, p.reg (.tag d) = shadow e (s.reg d)
  data : ∀ i ∈ S, ∀ f, get p (e i) (.val f) = word e (cell s i f)
  tags : ∀ i ∈ S, ∀ f, get p (e i) (.tag f) = shadow e (cell s i f)

variable {p q : Phys R F} {s : Mem R F} {S T : Finset ℕ} {e : Names}

theorem Contents.keep (h : Contents s S e p) (sub : T ⊆ S)
    (v : ∀ d, q.reg (.val d) = p.reg (.val d)) (t : ∀ d, q.reg (.tag d) = p.reg (.tag d))
    (a : ∀ i ∈ T, ∀ f, get q (e i) (.val f) = get p (e i) (.val f))
    (b : ∀ i ∈ T, ∀ f, get q (e i) (.tag f) = get p (e i) (.tag f)) :
    Contents s T e q :=
  ⟨fun d => (v d).trans (h.val d), fun d => (t d).trans (h.tag d),
   fun i hi f => (a i hi f).trans (h.data i (sub hi) f),
   fun i hi f => (b i hi f).trans (h.tags i (sub hi) f)⟩

def edit [DecidableEq F] (p : Phys R F) (a : ℕ) (f : Field F) (v : Word) : Phys R F :=
  {p with heap := p.heap.insert a (Function.update (get p a) f v)}

@[simp] theorem edit_reg [DecidableEq F] (p : Phys R F) (a f v) : (edit p a f v).reg = p.reg := rfl

@[simp] theorem get_edit [DecidableEq F] (p : Phys R F) (a f v b g) :
    get (edit p a f v) b g = if b = a ∧ g = f then v else get p b g := by
  by_cases h : b = a
  · subst b
    by_cases eq : g = f <;> simp [edit, get, eq, Function.update_of_ne]
  · simp [edit, get, Finmap.lookup_insert_of_ne _ h, h]

@[simp] theorem get_put [DecidableEq R] (p : Phys R F) (r v a f) : get (p.put r v) a f = get p a f := rfl

theorem edit_keys [DecidableEq F] {a : ℕ} (h : a ∈ p.heap.keys) (f v) :
    (edit p a f v).heap.keys = p.heap.keys := by
  have hk : (edit p a f v).heap.keys = insert a p.heap.keys := by
    ext; simp [edit, Finmap.mem_keys]
  exact hk.trans (Finset.insert_eq_of_mem h)

theorem wp_read [DecidableEq R] [DecidableEq F] {r a} (hr : p.reg r = .ptr a) (ha : a ∈ p.heap.keys) (f d)
    {post : Phys R F → Prop} (h : post (p.put d (get p a f))) :
    (Block.read r f d).WP p post := by
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp ha)
  refine ⟨a, row, hr, lk, ?_⟩
  simpa only [get, lk, Option.getD_some] using h

theorem wp_write [DecidableEq R] [DecidableEq F] {r a} (hr : p.reg r = .ptr a) (ha : a ∈ p.heap.keys) (f d)
    {post : Phys R F → Prop} (h : post (edit p a f (p.reg d))) :
    (Block.write r f d).WP p post := by
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp ha)
  refine ⟨a, row, hr, lk, ?_⟩
  have eg : get p a = row := by funext j; simp [get,lk]
  simpa only [edit, eg] using h

theorem Contents.put [DecidableEq R] (h : Contents s S e p) (d : R) (w : Word) :
    Contents (s.put d w) S e ((p.put (.val d) (word e w)).put (.tag d) (shadow e w)) := by
  refine ⟨?_,?_,h.data,h.tags⟩ <;> intro r <;> by_cases eq : r = d <;>
    simp [Mem.put, eq, Function.update_of_ne, h.val, h.tag]

theorem Contents.store [DecidableEq F] (h : Contents s S e p) {a row} (rd : s.heap.lookup a = some row)
    (f : F) (w : Word) :
    Contents {s with heap := s.heap.insert a (Function.update row f w)} S e
      (edit (edit p (e a) (.val f) (word e w)) (e a) (.tag f) (shadow e w)) := by
  refine ⟨h.val, h.tag, ?_, ?_⟩ <;> intro i hi g <;>
    simp only [get_edit, EmbeddingLike.apply_eq_iff_eq, Field.val.injEq, Field.tag.injEq,
      reduceCtorEq, and_false, ite_false, h.data i hi, h.tags i hi] <;>
    by_cases eq : i = a
  all_goals
    first
    | subst i; by_cases same : g = f <;> simp [cell, rd, same, Function.update_of_ne]
    | simp [eq, cell, Finmap.lookup_insert_of_ne _ eq]

theorem Contents.insert (h : Contents s S e p) {a} (ha : a ∉ s.heap.keys) :
    Contents {s with heap := s.heap.insert a (fun _ => .nil)} S e p := by
  have eq (i : ℕ) (f : F) :
      cell {s with heap := s.heap.insert a (fun _ => .nil)} i f = cell s i f := by
    by_cases he : i = a
    · subst i; simp [cell, Finmap.lookup_eq_none.mpr (mt Finmap.mem_keys.mpr ha)]
    · simp [cell, Finmap.lookup_insert_of_ne _ he]
  exact ⟨h.val, h.tag, fun i hi f => by rw [eq, h.data i hi],
    fun i hi f => by rw [eq, h.tags i hi]⟩

theorem Contents.erase (h : Contents s S e p) {a} (ha : s.heap.lookup a = some (fun _ => .nil)) :
    Contents {s with heap := s.heap.erase a} S e p := by
  have eq (i : ℕ) (f : F) : cell {s with heap := s.heap.erase a} i f = cell s i f := by
    by_cases he : i = a
    · subst i; simp [cell, ha]
    · simp [cell, Finmap.lookup_erase_ne he]
  exact ⟨h.val, h.tag, fun i hi f => by rw [eq, h.data i hi],
    fun i hi f => by rw [eq, h.tags i hi]⟩

variable [Fintype R] [Fintype F]

theorem Contents.rename (h : Contents s (support s) e p) {g : Names}
    (same : ∀ i ∈ support s, g i = e i) : Contents s (support s) g p := by
  have eq {w : Word} (le : ∀ i, hit w i ≤ refs s i) :
      word e w = word g w ∧ shadow e w = shadow g w := by
    cases w with
    | ptr i =>
      have mem : i ∈ support s := mem_support.mpr (lt_of_lt_of_le (by simp) (le i))
      simp [word,shadow,same i mem]
    | _ => exact ⟨rfl,rfl⟩
  have field (i : ℕ) (f : F) (j : ℕ) : hit (cell s i f) j ≤ refs s j := by
    cases rd : s.heap.lookup i with
    | none => simp [cell, rd]
    | some row => simpa [cell,rd] using field_le_refs (s:=s) rd f j
  exact ⟨fun d => (h.val d).trans (eq (reg_le_refs s d)).1,
    fun d => (h.tag d).trans (eq (reg_le_refs s d)).2,
    fun i hi f => by rw [same i hi,h.data i hi,(eq (field i f)).1],
    fun i hi f => by rw [same i hi,h.tags i hi,(eq (field i f)).2]⟩

end DCH.Opaque
