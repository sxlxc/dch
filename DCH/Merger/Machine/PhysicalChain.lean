module

public import DCH.FingerTree.UpdateProgram
public import DCH.Merger.Program
import Mathlib.Tactic

/-! A shell cell points to its point-bearing base at field zero. The
shell may participate in several linked lists through different fields. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical
open PointerMachine FingerTree.Code
open scoped Classical

structure Cell where
  addr : ℕ
  base : ℕ
  point : Point
deriving DecidableEq

def head : List Cell → Word
  | [] => .nil
  | q::_ => .ptr q.addr

def Base (h : Storage) (q : Cell) := ∃ r, h.lookup q.base = some r ∧ r 0 = .scalar q.point.1 ∧ r 1 = .scalar q.point.2

def Chain (h : Storage) (f : Fin 9) : List Cell → Prop
  | [] => True
  | q::qs => ∃ row, h.lookup q.addr = some row ∧ row 0 = .ptr q.base ∧ row f = head qs ∧ Base h q ∧ Chain h f qs

theorem Chain.tail {h f q qs} (c : Chain h f (q::qs)) : Chain h f qs := by
  obtain ⟨_,_,_,_,_,tail⟩ := c; exact tail

theorem Base.edit {h : Storage} {q : Cell} (ok : Base h q) {i : ℕ} {row : Fin 9 → Word}
    (lk : h.lookup i = some row) {f : Fin 9} (x : f ≠ 0) (y : f ≠ 1) (w : Word) :
    Base (h.insert i (Function.update row f w)) q := by
  obtain ⟨r,live,rx,ry⟩ := ok
  by_cases eq : q.base=i
  · rw [eq,lk] at live
    obtain rfl := Option.some.inj live
    exact ⟨Function.update row f w,by rw [eq,Finmap.lookup_insert],by simpa [Function.update,Ne.symm x] using rx,
      by simpa [Function.update,Ne.symm y] using ry⟩
  · exact ⟨r,by simpa [Finmap.lookup_insert_of_ne,eq] using live,rx,ry⟩

theorem Chain.edit {h : Storage} {f : Fin 9} {xs : List Cell} (ok : Chain h f xs)
    {i : ℕ} {row : Fin 9 → Word} (lk : h.lookup i = some row) {j : Fin 9} (x : j ≠ 0) (y : j ≠ 1)
    (safe : j ≠ f ∨ i ∉ xs.map Cell.addr) (w : Word) :
    Chain (h.insert i (Function.update row j w)) f xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨r,live,base,next,point,tail⟩ := ok
    have rest := ih tail (safe.imp_right (fun no mem => no (.tail _ mem)))
    have payload := point.edit lk x y w
    by_cases eq : q.addr = i
    · have diff : j ≠ f := safe.resolve_right (by simp [eq])
      rw [eq,lk] at live
      obtain rfl := Option.some.inj live
      exact ⟨Function.update row j w,by rw [eq,Finmap.lookup_insert],by simpa [Function.update,Ne.symm x] using base,
        by simpa [Function.update,Ne.symm diff] using next,payload,rest⟩
    · exact ⟨r,by simpa [Finmap.lookup_insert_of_ne,eq] using live,base,next,payload,rest⟩

def Preserves (h k : Storage) (f : Fin 9) : Prop :=
  h.keys = k.keys ∧ ∀ i j, j ≠ f → FingerTree.Code.read k i j = FingerTree.Code.read h i j

theorem Preserves.refl (h : Storage) (f : Fin 9) : Preserves h h f := ⟨rfl,fun _ _ _ => rfl⟩

theorem Preserves.trans {h k z : Storage} {f : Fin 9} (a : Preserves h k f) (b : Preserves k z f) : Preserves h z f :=
  ⟨a.1.trans b.1,fun i j ne => (b.2 i j ne).trans (a.2 i j ne)⟩

theorem Preserves.edit {h : Storage} {i : ℕ} {row : Fin 9 → Word} (lk : h.lookup i = some row)
    (f : Fin 9) (w : Word) : Preserves h (h.insert i (Function.update row f w)) f := by
  refine ⟨by rw [insertKeys,Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some lk)],?_⟩
  intro a g ne
  by_cases e : a=i
  · subst a
    simp [FingerTree.Code.read,lk,Function.update,ne]
  · simp [FingerTree.Code.read,Finmap.lookup_insert_of_ne,e]

theorem Preserves.chain {h k : Storage} {f j : Fin 9} (frame : Preserves h k j)
    (x : 0 ≠ j) (y : 1 ≠ j) (link : f ≠ j) {xs : List Cell} (s : Chain h f xs) : Chain k f xs := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨row,lk,base,next,⟨r,rd,rx,ry⟩,tail⟩ := s
    have readField (i : ℕ) (g : Fin 9) (ne : g ≠ j) (r : Fin 9 → Word) (live : h.lookup i = some r) :
        FingerTree.Code.read k i g = some (r g) := by rw [frame.2 i g ne]; simp [FingerTree.Code.read,live]
    obtain ⟨row',lk',eq⟩ := fetch (readField _ 0 x _ lk)
    obtain ⟨r',rd',ex⟩ := fetch (readField _ 0 x _ rd)
    refine ⟨row',lk',eq.trans base,?_,⟨r',rd',ex.trans rx,?_⟩,ih tail⟩
    · simpa [FingerTree.Code.read,lk',next] using readField _ f link _ lk
    · simpa [FingerTree.Code.read,rd',ry] using readField _ 1 y _ rd

end DCH.Merger.Physical
