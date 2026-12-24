module

public import DCH.Unified.Merger.SiteWorklist.Fuse
public import DCH.Unified.Merger.SiteWorklist.Loop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open Fusion
variable {f g h a : Rows 10} {w v : Word} {xs ys : List Site} {bs : List Span}

theorem WorklistRep.swap (r : WorklistRep f w xs g) (s : WorklistRep g v ys h) :
    ∃ k, WorklistRep f v ys k ∧ WorklistRep k w xs h := by
  induction s with
  | nil => exact ⟨_,.nil,r⟩
  | @cons i x xs tree rest one _ sep fresh ih =>
    obtain ⟨k,b,c⟩ := ih
    have d := c.grow sep
    have e : tree.Disjoint k := fun j m n => sep j m (c.sub n)
    exact ⟨_,.cons one b e (fun m => fresh (d.sub m)),d.addRow fresh _⟩

theorem Fusion.Link.extend (r : Link f w bs g) (d : a.Disjoint g) :
    Link (a ∪ f) w bs (a ∪ g) := by
  induction r with
  | nil => exact .nil
  | @cons i w x xs h _ n ih =>
    have na : i ∉ a := fun m => d i m (Finmap.mem_insert.mpr (.inl rfl))
    have sep : a.Disjoint h := fun j m u => d j m (Finmap.mem_insert.mpr (.inr u))
    rw [rows_union_comm d,← rows_insert_union na,rows_union_comm (rows_disjoint_comm sep)]
    exact .cons (ih sep) (by simp [n,na])

theorem Fusion.Link.move (r : Link f w bs g) (s : WorklistRep g v ys h) :
    ∃ k, WorklistRep f v ys k ∧ Link k w bs h := by
  induction s with
  | nil => exact ⟨_,.nil,r⟩
  | @cons i x xs tree rest one _ sep fresh ih =>
    obtain ⟨k,b,c⟩ := ih
    have d := c.extend sep
    have e : tree.Disjoint k := fun j m n => sep j m (c.sub n)
    exact ⟨_,.cons one b e (fun m => fresh (d.sub m)),d.grow fresh _⟩

theorem Fusion.Link.lookup (r : Link f w bs g) : Seed.Contains f g := by
  induction r with
  | nil => exact fun _ _ l => l
  | @cons i _ _ _ h _ n ih =>
    intro j row lk
    have rd := ih _ _ lk
    have ne : j ≠ i := fun e => n (e ▸ Finmap.mem_of_lookup_eq_some rd)
    rw [Finmap.lookup_insert_of_ne _ ne,rd]

theorem Fusion.Link.patch (r : Link f w bs g) {i} (m : i ∈ f) (row : Row) :
    Link (f.insert i row) w bs (g.insert i row) := by
  induction r with
  | nil => exact .nil
  | @cons j w x xs h a fresh ih =>
    have ne : i ≠ j := fun e => fresh (e ▸ a.sub m)
    rw [Finmap.insert_insert_of_ne _ (Ne.symm ne)]
    exact .cons ih (by simp [fresh,Ne.symm ne])

end DCH.Unified.Merger.SiteWorklist
