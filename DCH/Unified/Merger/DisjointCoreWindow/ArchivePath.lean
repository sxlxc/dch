module
public import DCH.Unified.Merger.DisjointCoreWindow.SpliceLane
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

namespace ArchivePath

def Walk (h : Heap) (j : Fin 10) : List ℕ → Prop
  | [] => True
  | i::xs => (∃ r, h.lookup i = some r ∧ r j = front xs) ∧ Walk h j xs

def Both (h : Heap) (xs : List ℕ) := Walk h 1 xs ∧ Walk h 0 xs.reverse

variable {h g : Heap} {j k : Fin 10} {xs l r : List ℕ} {i : ℕ} {p : Option ℕ}

theorem Walk.head (w : Walk h j (l ++ i::r)) :
    ∃ q, h.lookup i = some q ∧ q j = front r := by
  induction l with
  | nil => exact w.1
  | cons _ _ ih => exact ih w.2

theorem Walk.member (w : Walk h j xs) (m : i ∈ xs) : i ∈ h := by
  obtain ⟨l,r,e⟩ := List.append_of_mem m
  rw [e] at w
  obtain ⟨_,rd,_⟩ := w.head
  exact Finmap.mem_of_lookup_eq_some rd

theorem Walk.move (w : Walk h j xs)
    (keep : ∀ i ∈ xs, ∀ q, h.lookup i = some q →
      ∃ z, g.lookup i = some z ∧ z j = q j) : Walk g j xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨⟨q,rd,top⟩,tail⟩ := w
    obtain ⟨z,lk,eq⟩ := keep i List.mem_cons_self q rd
    exact ⟨⟨z,lk,eq.trans top⟩,ih tail (fun _ m => keep _ (.tail _ m))⟩

theorem Walk.update (w : Walk h j xs) (a : Word) (keep : j ≠ k ∨ ∀ i ∈ xs, p ≠ some i) :
    Walk (updField h p k a) j xs := by
  apply w.move
  intro i m q lk
  by_cases hit : p = some i
  · rw [hit]
    exact ⟨_,updField_lookup_self _ _ lk,
      Function.update_of_ne (keep.resolve_right fun e => e _ m hit) ..⟩
  exact ⟨q,(updField_lookup_ne _ _ hit).trans lk,rfl⟩

theorem Walk.bypass (w : Walk h j (l ++ i::r)) (nd : (l ++ i::r).Nodup) :
    Walk (updField h l.getLast? j (front r)) j (l ++ r) := by
  induction l with
  | nil => rw [List.getLast?_nil,updField_none];exact w.2
  | cons x xs ih =>
    obtain ⟨⟨q,lk,hh⟩,rest⟩ := w
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp nd
    cases xs with
    | nil =>
      refine ⟨⟨_,updField_lookup_self _ _ lk,Function.update_self ..⟩,?_⟩
      have path : Walk h j r := rest.2
      apply path.update
      exact .inr fun y m e => fresh (List.mem_cons_of_mem _ ((show y = x from (Option.some.inj e).symm) ▸ m))
    | cons y ys =>
      have eq : (x::y::ys).getLast? = (y::ys).getLast? := by simp
      rw [eq]
      have diff : (y::ys).getLast? ≠ some x := fun e =>
        fresh (List.mem_append_left _ (List.mem_of_getLast? e))
      exact ⟨⟨q,(updField_lookup_ne _ _ diff).trans lk,hh⟩,ih rest unique⟩

def excise (h : Heap) (p q : Option ℕ) :=
  updField (updField h p 1 (optPtr q)) q 0 (optPtr p)

theorem cut (w : Both h (l ++ i::r)) (nd : (l ++ i::r).Nodup) :
    Both (excise h l.getLast? r.head?) (l ++ r) := by
  refine ⟨(w.1.bypass nd).update _ (.inl (by decide)),?_⟩
  have rev := w.2
  have uniq := List.nodup_reverse.mpr nd
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at rev uniq
  have post := (rev.update (optPtr r.head?) (.inl (by decide : (0 : Fin 10) ≠ 1))
    (p:=l.getLast?)).bypass uniq
  simpa only [List.getLast?_reverse,front,List.head?_reverse,List.reverse_append,excise] using post

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow
