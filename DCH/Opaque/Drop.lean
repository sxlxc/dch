module

public import DCH.Opaque.Adjust
public import DCH.Opaque.Links
import Mathlib.Tactic

/-! A zero count means that the virtual row has been released and no
register or live field refers to the name. Its physical slot can be freed. -/
@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine HeapFrame

variable {R F : Type} [DecidableEq R] [DecidableEq F] [Fintype R] [Fintype F]
  {p : Phys R F} {s : Mem R F} {S : Finset ℕ} {e : Names} {c : ℕ → ℕ}

def collect : Code R F := .seq (unlink false) (.release (.tmp 4))

theorem Pending.collect (h : Pending s S (refs s) e p) {a} (mem : a ∈ S)
    (addr : p.reg (.tmp 4) = .ptr (e a)) (left : S.erase a = support s) :
    (Opaque.collect (R:=R) (F:=F)).WP p (fun q => Rep s e q ∧ IOEq p q) := by
  rw [Opaque.collect,Block.WP]
  apply (h.book.all.unlink h.book.heap mem addr).mono
  rintro q ⟨all,u⟩
  have reg : q.reg (.tmp 4) = .ptr (e a) :=
    (u.regs _ (by intro eq; cases eq) (by intro eq; cases eq) (by intro eq; cases eq)
      (by intro eq; cases eq) (by intro eq; cases eq)).trans addr
  have live : e a ∈ q.heap.keys := u.keys.symm ▸ h.book.heap a mem
  refine ⟨e a, reg, Finmap.mem_keys.mp live, ?_⟩
  let t : Phys R F := {q with heap := q.heap.erase (e a)}
  have keep (i) (hi : i ∈ support s) (f) : get t (e i) f = get q (e i) f := by
    rw [← left] at hi
    simp [t,get, Finmap.lookup_erase_ne (e.injective.ne (Finset.mem_erase.mp hi).1)]
  have sub : support s ⊆ S := left ▸ Finset.erase_subset _ _
  rw [left] at all
  have rows := h.book.live.unchanged u (by decide)
  change Rep s e t ∧ IOEq p t
  refine ⟨⟨⟨?_,all.congr (q:=t) (fun _ _ => rfl) rfl rfl
      (fun i hi => keep i hi _) (fun i hi => keep i hi _),
    rows.congr (q:=t) (fun _ _ => rfl) rfl rfl (fun i hi => keep i (live_sub s hi) _)
      (fun i hi => keep i (live_sub s hi) _),?_,?_⟩,
    (h.contents.unchanged u).keep (q:=t) sub (fun _ => rfl) (fun _ => rfl)
      (fun i hi _ => keep i hi _) (fun i hi _ => keep i hi _)⟩,
    fun i => u.regs _ (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  · simp only [t,Finmap.keys_erase,u.keys,h.book.keys,← left,Finset.image_erase e.injective]
  · intro i hi
    rw [keep i hi,u.fields _ _ (by simp [prev]) (by simp [next]), h.book.id i (sub hi)]
  · intro i hi
    rw [keep i hi,u.fields _ _ (by simp [prev]) (by simp [next]), h.book.count i (sub hi)]

def decrement : Code R F :=
  .seq (.clear (.tmp 12)) <|
  .eq (.tmp 4) (.tmp 12) .skip <|
  .seq (changeCount 4 .sub) <|
  .seq (.const 0 (.tmp 11)) (.eq (.tmp 10) (.tmp 11) collect .skip)

theorem Pending.decrement (h : Pending s S c e p) {w : Word}
    (tag : p.reg (.tmp 4) = shadow e w) (pos : ∀ i, i ∈ S ↔ 0 < c i)
    (eq : ∀ i, refs s i + hit w i = c i) :
    (Opaque.decrement (R:=R) (F:=F)).WP p (fun q => Rep s e q ∧ IOEq p q) := by
  rw [Opaque.decrement,Block.WP,Block.WP,Block.WP]
  let q := p.put (.tmp 12) .nil
  have v : Pending s S c e q := h.tmp (by decide) _
  have io : IOEq p q := by intro i; simp [q,Mem.put]
  have ptr : q.reg (.tmp 4) = shadow e w := by simp [q,Mem.put,tag]
  rw [ptr, show q.reg (.tmp 12) = .nil by simp [q,Mem.put]]
  cases w with
  | ptr a =>
    have ca : c a = refs s a + 1 := by simpa using (eq a).symm
    have mem : a ∈ S := (pos _).mpr (by omega)
    have other (i : ℕ) (ne : i ≠ a) : refs s i = c i := by simpa [Ne.symm ne] using eq i
    rw [ite_eq_right (by simp [shadow]),Block.WP]
    apply (v.changeCount mem (r:=4) (by decide) ptr .sub
      (by simp [ca,Arithmetic.eval]) other).mono
    rintro u ⟨m,same,reg,count⟩
    rw [Block.WP,Block.WP,Block.WP]
    let t := u.put (.tmp 11) (.scalar 0)
    have k : Pending s S (refs s) e t := m.tmp (by decide) _
    have keep : IOEq p t := (io.trans same).trans (by intro i; simp [t,Mem.put])
    rw [show t.reg (.tmp 10) = .scalar (refs s a) by simp [t,Mem.put,count],
        show t.reg (.tmp 11) = .scalar 0 by simp [t,Mem.put]]
    by_cases zero : refs s a = 0
    · rw [ite_eq_left (by simp [zero])]
      have left : S.erase a = support s := by
        ext i; by_cases he : i = a
        · subst i; simp [zero]
        · simp [pos,other i he,he]
      apply (k.collect mem (by simp [t,Mem.put,reg,ptr,shadow]) left).mono
      exact fun _ z => ⟨z.1, keep.trans z.2⟩
    · rw [ite_eq_right (by simp [zero]),Block.WP]
      have left : S = support s := by
        ext i; by_cases he : i = a
        · subst i; simp [mem, Nat.pos_of_ne_zero zero]
        · simp [pos,other i he]
      subst S
      exact ⟨⟨k.book,k.contents⟩,keep⟩
  | _ =>
    have same : refs s = c := by funext i; simpa using eq i
    subst c
    have left : S = support s := by ext i; rw [pos,mem_support]
    subst S
    rw [ite_eq_left (by rfl),Block.WP]
    exact ⟨⟨v.book,v.contents⟩,io⟩

end DCH.Opaque
