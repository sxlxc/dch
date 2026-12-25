module

public import DCH.Opaque.Layout
public import DCH.Opaque.Neighbors

/-! Two sorted lists share the same cells. A missing neighbor is encoded
by nil, with a dedicated register for each endpoint. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine Neighbors

def first (b : Bool) : Scratch := if b then 2 else 0
def last (b : Bool) : Scratch := if b then 3 else 1
def prev (b : Bool) : Metadata := if b then 2 else 0
def next (b : Bool) : Metadata := if b then 3 else 1

variable {R F : Type} {S L : Finset ℕ} {b : Bool} {e e' : ℕ ↪ ℕ} {p q : Phys R F}

def InHeap (S : Finset ℕ) (e : ℕ ↪ ℕ) (p : Phys R F) := ∀ i ∈ S, e i ∈ p.heap.keys

structure Links (b : Bool) (S : Finset ℕ) (e : ℕ ↪ ℕ) (p : Phys R F) : Prop where
  first : p.reg (.tmp (first b)) = ptr e (right S none)
  last : p.reg (.tmp (last b)) = endPtr S e
  prev : ∀ i ∈ S, get p (e i) (.meta (prev b)) = ptr e (left S (some i))
  next : ∀ i ∈ S, get p (e i) (.meta (next b)) = ptr e (right S (some i))

structure Unchanged (b : Bool) (p q : Phys R F) : Prop where
  keys : q.heap.keys = p.heap.keys
  regs : ∀ r, r ≠ .tmp (first b) → r ≠ .tmp (last b) → r ≠ .tmp 6 → r ≠ .tmp 7 →
    r ≠ .tmp 8 → q.reg r = p.reg r
  fields : ∀ a f, f ≠ .meta (prev b) → f ≠ .meta (next b) → get q a f = get p a f

theorem endPtr_empty (e : ℕ ↪ ℕ) : endPtr ∅ e = .nil := by simp [endPtr, left, ptr]

theorem endPtr_some (e : ℕ ↪ ℕ) (h : L.Nonempty) :
    ∃ i ∈ L, i+1 = L.sup Nat.succ ∧ endPtr L e = .ptr (e i) := by
  have mx := L.max'_mem h
  refine ⟨_,mx,le_antisymm (Finset.le_sup (f := Nat.succ) mx)
    (Finset.sup_le fun b hb => Nat.succ_le_succ (Finset.le_max' _ b hb)),?_⟩
  have g : Gap L (some (L.max' h)) none :=
    ⟨before_none_right,fun a ha lt _ => (not_lt.mpr (Finset.le_max' _ a ha)) (before_some.mp lt)⟩
  rw [endPtr,g.left_eq (inside_some.mpr mx)]
  rfl

theorem Links.empty (h₁ : p.reg (.tmp (Opaque.first b)) = .nil) (h₂ : p.reg (.tmp (Opaque.last b)) = .nil) :
    Links b ∅ e p := by
  exact ⟨by simp [h₁,right,ptr],h₂.trans (endPtr_empty _).symm,by simp,by simp⟩

private theorem ptr_congr (same : ∀ i ∈ S, e' i = e i) {j : Option ℕ} (inside : Inside S j) :
    ptr e' j = ptr e j := by
  cases j with
  | none => rfl
  | some i => simp [ptr,same i (inside i rfl)]

theorem Links.congr (h : Links b S e p) (same : ∀ i ∈ S, e' i = e i)
    (h₁ : q.reg (.tmp (Opaque.first b)) = p.reg (.tmp (Opaque.first b)))
    (h₂ : q.reg (.tmp (Opaque.last b)) = p.reg (.tmp (Opaque.last b)))
    (h₃ : ∀ i ∈ S, get q (e i) (.meta (Opaque.prev b)) = get p (e i) (.meta (Opaque.prev b)))
    (h₄ : ∀ i ∈ S, get q (e i) (.meta (Opaque.next b)) = get p (e i) (.meta (Opaque.next b))) :
    Links b S e' q := by
  constructor
  · rw [h₁,h.first,ptr_congr same (right_spec _ _).1]
  · rw [h₂,h.last,endPtr,endPtr,ptr_congr same (left_spec _ _).1]
  · intro i hi
    rw [same i hi,h₃ i hi,h.prev i hi,ptr_congr same (left_spec _ _).1]
  · intro i hi
    rw [same i hi,h₄ i hi,h.next i hi,ptr_congr same (right_spec _ _).1]

theorem Links.unchanged {c : Bool} (h : Links b S e p) (same : Unchanged c p q)
    (ne : b ≠ c) : Links b S e q := by
  apply h.congr (fun _ _ => rfl)
  all_goals
    first | apply same.regs | intro i hi; apply same.fields
    all_goals cases b <;> cases c <;> first | exact (ne rfl).elim | exact fun e => by cases e

end DCH.Opaque
