module

public import DCH.Unified.Merger.PosState.Discover
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Shelves
open SiteWorklistFast (FastSite)

structure Shelf where
  book : ℕ
  site : ℕ
  left : ℕ
  right : ℕ

def mark (at_ : Word) (i : ℕ) : Row :=
  Function.update (Function.update (Function.update (fun _ => .nil) 0 at_) 2 (.ptr i)) 3 (.ptr i)

def siteRow (b : Bool) (x : FastSite) (s : Shelf) : Row :=
  Function.update (Function.update (directoryRow (.ptr s.left) (.ptr s.right)
    (.scalar (if b then 1 else 0))) 3 x.cell.splitterHandle) 4 (.ptr s.book)

def bound (x : FastSite) (s : Shelf) : FastSite :=
  { x with cell := {x.cell with leftBound := .ptr s.left, rightBound := .ptr s.right} }

theorem bound_row (x : FastSite) (s : Shelf) :
    (bound x s).cell.row = Function.update (Function.update x.cell.row 1 (.ptr s.left)) 2
      (.ptr s.right) := by
  funext f;fin_cases f <;> rfl

def add (h : Rows 10) (b : Bool) (x : FastSite) (s : Shelf) :=
  (((h.insert s.book (bound x s).cell.row).insert s.left (mark x.cell.first s.site)).insert
    s.right (mark x.cell.last s.site)).insert s.site (siteRow b x s)

structure Fresh (h : Rows 10) (s : Shelf) : Prop where
  book : s.book ∉ h
  left : s.left ≠ s.book ∧ s.left ∉ h
  right : s.right ≠ s.left ∧ s.right ≠ s.book ∧ s.right ∉ h
  site : s.site ≠ s.right ∧ s.site ≠ s.left ∧ s.site ≠ s.book ∧ s.site ∉ h

variable {h f : Rows 10} {s : Shelf} {b : Bool} {x : FastSite}

theorem Fresh.frame (z : Fresh (h ∪ f) s) : Fresh h s ∧ Fresh f s := by
  obtain ⟨a,⟨b,c⟩,⟨d,e,g⟩,i,j,k,l⟩ := z
  simp only [Finmap.mem_union,not_or] at a c g l
  exact ⟨⟨a.1,⟨b,c.1⟩,⟨d,e,g.1⟩,i,j,k,l.1⟩,a.2,⟨b,c.2⟩,⟨d,e,g.2⟩,i,j,k,l.2⟩

theorem Fresh.join (z : Fresh h s) (y : Fresh f s) : Fresh (h ∪ f) s :=
  ⟨by simp [z.book,y.book],⟨z.left.1,by simp [z.left.2,y.left.2]⟩,
    ⟨z.right.1,z.right.2.1,by simp [z.right.2.2,y.right.2.2]⟩,
    z.site.1,z.site.2.1,z.site.2.2.1,by simp [z.site.2.2.2,y.site.2.2.2]⟩

theorem add_frame (h f : Rows 10) (b : Bool) (x : FastSite) (s : Shelf) :
    add (h ∪ f) b x s = add h b x s ∪ f := by simp only [add,Finmap.insert_union]

theorem Fresh.dis (z : Fresh f s) (df : h.Disjoint f) : (add h b x s).Disjoint f :=
  rows_disjoint_insert_left (rows_disjoint_insert_left (rows_disjoint_insert_left
    (rows_disjoint_insert_left df z.book) z.left.2) z.right.2.2) z.site.2.2.2

theorem Fresh.sub (z : Fresh h s) : Seed.Contains h (add h b x s) := by
  intro i r lk
  have m : i ∈ h := Finmap.mem_of_lookup_eq_some lk
  have ne (j) (n : j ∉ h) : i ≠ j := fun e => n (e ▸ m)
  simp only [add,Finmap.lookup_insert_of_ne _ (ne _ z.site.2.2.2),
    Finmap.lookup_insert_of_ne _ (ne _ z.right.2.2),Finmap.lookup_insert_of_ne _ (ne _ z.left.2),
    Finmap.lookup_insert_of_ne _ (ne _ z.book),lk]

theorem Fresh.card (z : Fresh h s) : (add h b x s).keys.card = h.keys.card+4 := by
  obtain ⟨a,⟨b,c⟩,⟨d,e,g⟩,i,j,k,l⟩ := z
  unfold add
  rw [keys_insert_card_of_notMem _ (by rw [Finmap.mem_keys];simp [i,j,k,l]),
    keys_insert_card_of_notMem _ (by rw [Finmap.mem_keys];simp [d,e,g]),
    keys_insert_card_of_notMem _ (by rw [Finmap.mem_keys];simp [b,c]),
    keys_insert_card_of_notMem _ (fun m => a (Finmap.mem_keys.mp m))]

end Shelves

end DCH.Unified.Merger.PosState
