module

public import DCH.Opaque.Rep
import Mathlib.Tactic

/-! Accounting for overwrites. Increment the new reference before dropping
the old one, so even a self-copy keeps the same physical slot. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame
variable {R F : Type} {p q : Phys R F} {s : Mem R F} {S : Finset ℕ}
  {e : Names} {c d : ℕ → ℕ}

/-- The data are already updated, but the counts may still be in transition. -/
structure Pending (s : Mem R F) (S : Finset ℕ) (c : ℕ → ℕ) (e : Names) (p : Phys R F) : Prop where
  book : Book s.heap.keys S c e p
  contents : Contents s S e p

def IOEq (p q : Phys R F) := ∀ i, q.reg (.io i) = p.reg (.io i)

theorem IOEq.trans {u : Phys R F} (h : IOEq p q) (k : IOEq q u) : IOEq p u :=
  fun i => (k i).trans (h i)

variable [DecidableEq R] [DecidableEq F]

omit [DecidableEq F] in
theorem Pending.tmp (h : Pending s S c e p) {i : Scratch} (hi : 4 ≤ i.val) (v) :
    Pending s S c e (p.put (.tmp i) v) := ⟨h.book.tmp hi v, h.contents.tmp i v⟩

def changeCount (r : Scratch) (op : Arithmetic) : Code R F :=
  .seq (.read (.tmp r) (.meta 5) (.tmp 10)) <|
  .seq (.const 1 (.tmp 11)) <|
  .seq (.arith op (.tmp 10) (.tmp 11) (.tmp 10)) <|
  .write (.tmp r) (.meta 5) (.tmp 10)

theorem Pending.changeCount (h : Pending s S c e p) {a} (mem : a ∈ S)
    {r : Scratch} (small : r.val < 10) (addr : p.reg (.tmp r) = .ptr (e a))
    (op : Arithmetic) (eq : op.eval (c a) 1 = (d a : ℝ)) (same : ∀ i, i ≠ a → d i = c i) :
    (Opaque.changeCount r op).WP p (fun q => Pending s S d e q ∧ IOEq p q ∧
      q.reg (.tmp 4) = p.reg (.tmp 4) ∧ q.reg (.tmp 10) = .scalar (d a)) := by
  rw [Opaque.changeCount,Block.WP]
  apply wp_read addr (h.book.heap _ mem)
  rw [h.book.count _ mem,Block.WP,Block.WP,Block.WP,Block.WP]
  refine ⟨c a, 1, by simp [Mem.put], by simp [Mem.put], ?_⟩
  rw [eq]
  let q := ((p.put (.tmp 10) (.scalar (c a))).put (.tmp 11) (.scalar 1)).put (.tmp 10) (.scalar (d a))
  have ptr : q.reg (.tmp r) = .ptr (e a) := by
    have ne : r ≠ 10 := by intro h; subst r; contradiction
    have ne' : r ≠ 11 := by intro h; subst r; contradiction
    simp [q, Mem.put, ne, ne', addr]
  apply wp_write ptr (show e a ∈ q.heap.keys from h.book.heap a mem)
  rw [show q.reg (.tmp 10) = .scalar (d a) by simp [q,Mem.put]]
  have v : Pending s S c e q :=
    ((h.tmp (i:=10) (by decide) _).tmp (i:=11) (by decide) _).tmp (i:=10) (by decide) _
  exact ⟨⟨v.book.bump mem d same, v.contents.bump _ _⟩,
    by intro i; simp [q,Mem.put], by simp [q,Mem.put], by simp [q,Mem.put]⟩

def increment : Code R F :=
  .seq (.clear (.tmp 12)) (.eq (.tmp 9) (.tmp 12) .skip (changeCount 9 .add))

theorem Pending.increment (h : Pending s S c e p) {w : Word}
    (tag : p.reg (.tmp 9) = shadow e w) (ok : ∀ i, w = .ptr i → i ∈ S)
    (eq : ∀ i, d i = c i + hit w i) :
    (Opaque.increment (R:=R) (F:=F)).WP p (fun q => Pending s S d e q ∧ IOEq p q ∧
      q.reg (.tmp 4) = p.reg (.tmp 4)) := by
  rw [Opaque.increment,Block.WP,Block.WP,Block.WP]
  let q := p.put (.tmp 12) .nil
  have v : Pending s S c e q := h.tmp (by decide) _
  have ptr : q.reg (.tmp 9) = shadow e w := by simp [q,Mem.put,tag]
  rw [ptr, show q.reg (.tmp 12) = .nil by simp [q,Mem.put]]
  cases w with
  | ptr a =>
    rw [ite_eq_right (by simp [shadow])]
    apply (v.changeCount (d:=d) (ok _ rfl) (r:=9) (by decide) ptr .add
      (by simp [eq,Arithmetic.eval]) (by intro i ne; simp [eq, Ne.symm ne])).mono
    rintro t ⟨next,io,k,_⟩
    exact ⟨next,fun i => (io i).trans (by simp [q,Mem.put]),k.trans (by simp [q,Mem.put])⟩
  | _ =>
    have same : d = c := by funext i; simp [eq]
    subst d
    rw [ite_eq_left (by rfl),Block.WP]
    exact ⟨v,by intro i; simp [Mem.put],by simp [Mem.put]⟩

end DCH.Opaque
