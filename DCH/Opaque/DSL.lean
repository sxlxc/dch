module

public import DCH.Machine

/-! Straight-line blocks for implementing a machine instruction. Branches may
select different blocks. Allocation is demonic, so a precondition has to cover
all addresses outside the live heap. -/

@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine

structure Mem (R F : Type) where
  reg : R → Word
  heap : Finmap (fun _ : ℕ => F → Word)

inductive Block (R F : Type) where
  | skip
  | seq (b c : Block R F)
  | clear (d : R)
  | const (v : ℝ) (d : R)
  | copy (src dst : R)
  | arith (op : Arithmetic) (x y dst : R)
  | alloc (dst : R)
  | release (p : R)
  | read (p : R) (f : F) (dst : R)
  | write (p : R) (f : F) (src : R)
  | eq (x y : R) (yes no : Block R F)
  | lt (x y : R) (yes no : Block R F)

variable {R F : Type} [DecidableEq R] [DecidableEq F]

def Mem.put (s : Mem R F) (d : R) (w : Word) :=
  {s with reg := Function.update s.reg d w}

/-- A total weakest precondition. Invalid instructions cannot establish it. -/
def Block.WP : Block R F → Mem R F → (Mem R F → Prop) → Prop
  | .skip, s, post => post s
  | .seq b c, s, post => b.WP s (fun t => c.WP t post)
  | .clear d, s, post => post (s.put d .nil)
  | .const v d, s, post => post (s.put d (.scalar v))
  | .copy src dst, s, post => post (s.put dst (s.reg src))
  | .arith op x y dst, s, post =>
    ∃ a b, s.reg x = .scalar a ∧ s.reg y = .scalar b ∧
      post (s.put dst (.scalar (op.eval a b)))
  | .alloc dst, s, post =>
    ∀ a, a ∉ s.heap.keys →
      post {s.put dst (.ptr a) with heap := s.heap.insert a (fun _ => .nil)}
  | .release p, s, post =>
    ∃ a, s.reg p = .ptr a ∧ a ∈ s.heap ∧ post {s with heap := s.heap.erase a}
  | .read p f dst, s, post =>
    ∃ a row, s.reg p = .ptr a ∧ s.heap.lookup a = some row ∧ post (s.put dst (row f))
  | .write p f src, s, post =>
    ∃ a row, s.reg p = .ptr a ∧ s.heap.lookup a = some row ∧
      post {s with heap := s.heap.insert a (Function.update row f (s.reg src))}
  | .eq x y yes no, s, post =>
    if s.reg x = s.reg y then yes.WP s post else no.WP s post
  | .lt x y yes no, s, post =>
    ∃ a b, s.reg x = .scalar a ∧ s.reg y = .scalar b ∧
      (if a < b then yes.WP s post else no.WP s post)

theorem Block.WP.mono {b : Block R F} {s : Mem R F} {post post' : Mem R F → Prop}
    (h : b.WP s post) (imp : ∀ t, post t → post' t) : b.WP s post' := by
  induction b generalizing s post post' with
  | skip | clear | const | copy => exact imp _ h
  | seq b c ib ic => exact ib h (fun _ ht => ic ht imp)
  | arith => obtain ⟨a, b, ha, hb, hp⟩ := h; exact ⟨a, b, ha, hb, imp _ hp⟩
  | alloc => exact fun a ha => imp _ (h a ha)
  | release => obtain ⟨a, ha, live, hp⟩ := h; exact ⟨a, ha, live, imp _ hp⟩
  | read | write => obtain ⟨a, r, ha, hr, hp⟩ := h; exact ⟨a, r, ha, hr, imp _ hp⟩
  | eq x y yes no iy ino =>
    simp only [Block.WP] at *
    split at h <;> rename_i hh <;> simp only [hh, ite_true, ite_false] <;>
      first | exact iy h imp | exact ino h imp
  | lt x y yes no iy ino =>
    obtain ⟨a, b, ha, hb, hp⟩ := h
    refine ⟨a, b, ha, hb, ?_⟩
    by_cases less : a < b
    · rw [ite_eq_left less] at hp ⊢; exact iy hp imp
    · rw [ite_eq_right less] at hp ⊢; exact ino hp imp

end DCH.Opaque
