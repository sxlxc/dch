module
public import DCH.Unified.Merger.SpineFront.LocatorSplice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane CutList
variable {h g : Heap} {a b j : ℕ} {l r xs : List ℕ}

theorem DLinks.replace (old : DLinks h ((l ++ [a]) ++ j :: b :: r))
    (nd : ((l ++ [a]) ++ j :: b :: r).Nodup)
    (carry : ∀ i ∈ (l ++ [a]) ++ b :: r, ∀ p n, DCell h i p n →
      DCell g i (if i = b then backPtr (a::xs) else p)
        (if i = a then front (xs ++ [b]) else n))
    (patch : DPart g (l ++ [a]) xs (b::r)) :
    DLinks g (((l ++ [a]) ++ xs) ++ b :: r) := by
  obtain ⟨west,east,sep⟩ := List.nodup_append.mp nd
  have left : DPart g [] (l ++ [a]) (xs ++ b :: r) := by
    intro u i v eq
    have m : i ∈ l ++ [a] := by simp [eq]
    have ne : i ≠ b := sep _ m _ (by simp)
    have cell := carry i (List.mem_append_left _ m) _ _
      (old u i (v ++ j :: b :: r) (by rw [eq,List.append_assoc,List.cons_append]))
    have last : backPtr (u ++ i::v) = .ptr a := by rw [←eq];simp [backPtr,optPtr]
    have step := last_ptr (by rw [←eq];exact west) last (xs ++ b::r) (front (v ++ j::b::r))
      (by cases v <;> simp [front])
    rw [show front (xs ++ b::r) = front (xs ++ [b]) by cases xs <;> rfl] at step
    rw [ite_eq_right ne,step] at cell
    exact cell
  have right : DPart g ((l ++ [a]) ++ xs) (b::r) [] := by
    intro u i v eq
    have m : i ∈ b::r := by simp [eq]
    have ne : i ≠ a := (sep a (by simp) _ (.tail j m)).symm
    have cell := carry i (List.mem_append_right _ m) _ _
      (old ((l ++ [a]) ++ j :: u) i v (by rw [eq,List.append_assoc (l ++ [a]),List.cons_append]))
    have first : front (u ++ i::v) = .ptr b := by rw [←eq];rfl
    have step := first_ptr (by rw [←eq];exact (List.nodup_cons.mp east).2) first ((l ++ [a]) ++ xs)
      (backPtr ((l ++ [a]) ++ j::u)) (by
        intro nz
        rw [←List.singleton_append (x:=j),← List.append_assoc,backPtr,
          List.getLast?_append_of_ne_nil _ nz];rfl)
    rw [show backPtr ((l ++ [a]) ++ xs) = backPtr (a::xs) by
      rw [List.append_assoc,List.singleton_append,backPtr,List.getLast?_append_of_ne_nil _ (by simp)]
      rfl] at step
    rw [ite_eq_right ne,step] at cell
    rw [List.append_nil];exact cell
  have path : DPart g [] (((l ++ [a]) ++ xs) ++ b::r) [] := by
    apply DPart.append
    · rw [List.append_nil];exact left.append patch
    exact right
  intro u i v eq
  simpa using path u i v eq

end DCH.Unified.Merger.SpineFront
