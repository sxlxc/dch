module
public import DCH.Unified.Merger.SpineFront.LocatorLinks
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
variable {h g : Heap} {i j : ℕ} {xs ys l r : List ℕ} {p n : Word} {a b : Pair}
  {t : InitLane.Wide} {e : Option Endpoints} {k : Heap}

theorem DCell.existing (c : DCell h i p n) (ends : Ends t k xs ys e)
    (off : i ∉ k) (ne : i ≠ b.node) :
    DCell (linked h a b e) i (if i = b.loc then backPtr (a.loc::xs) else p)
      (if i = a.loc then front (xs ++ [b.loc]) else n) := by
  cases ends with
  | empty => exact c.pair ne
  | @segment _ _ e _ mem first last _ _ =>
    have x : i ≠ e.start.loc := fun eq => off (eq.symm ▸ mem.1)
    have y : i ≠ e.stop.loc := fun eq => off (eq.symm ▸ mem.2.1)
    have z : i ≠ e.start.node := fun eq => off (eq.symm ▸ mem.2.2.1)
    have left : backPtr (a.loc::xs) = .ptr e.stop.loc := by
      rw [front,List.head?_reverse] at last
      cases xs with
      | nil => contradiction
      | cons => exact last
    have right : front (xs ++ [b.loc]) = .ptr e.start.loc := by
      cases xs with
      | nil => contradiction
      | cons => exact first
    have res := (c.pair (a:=a) z).pair (a:=e.stop) ne
    rw [ite_eq_right x,ite_eq_right y] at res
    rw [left,right];exact res

theorem DLinks.patch (links : DLinks k xs) (nd : xs.Nodup) (ends : Ends t k xs ys e)
    (sep : ∀ i ∈ xs, ∀ j ∈ ys, i ≠ j)
    (off : ∀ i ∈ xs, i ≠ a.loc ∧ i ≠ b.loc ∧ i ≠ b.node) :
    DPart (linked (k ∪ h) a b e) (l ++ [a.loc]) xs (b.loc::r) := by
  intro u i v eq
  have m : i ∈ xs := by simp [eq]
  obtain ⟨x,y,z⟩ := off i m
  have cell := links u i v eq
  obtain ⟨_,lk,_⟩ := links u i v eq
  have c := cell.move (g:=k ∪ h) (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk))
  cases ends with
  | empty => contradiction
  | @segment _ _ e _ _ first last start _ =>
    have ne : i ≠ e.start.node := by
      cases ys with
      | nil => contradiction
      | cons j ys => exact sep _ m _ (by rw [← show j = e.start.node from Word.ptr.inj start];simp)
    have res := (c.pair (a:=a) ne).pair (a:=e.stop) z
    rw [ite_eq_right x,ite_eq_right y] at res
    rw [front,List.head?_reverse] at last
    subst xs
    rw [← first_ptr nd first (l ++ [a.loc]) (backPtr u) (fun _ => rfl),
      ← last_ptr nd last (b.loc::r) (front v) (fun _ => rfl),
      show backPtr (l ++ [a.loc]) = .ptr a.loc by simp [backPtr,optPtr]]
    exact res

end DCH.Unified.Merger.SpineFront
