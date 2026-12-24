module

public import DCH.Unified.Merger.MergerReplaceCycle.Twin
public import DCH.Unified.Merger.MergerReplace.ReportSlice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplaceCycle.Shared
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace Splice CertRefine
open FingerTree24Mut (Step)
open scoped Classical

variable {a b : Cut} {h f : Rows 10}

/-- The base and the visible successor are the two fields read by the
publication routine. Preserve both even on a shared directory update. -/
def Keeps (h g : Rows 10) (i base : ℕ) (next : Word) :=
  base ∉ h → ∃ r, g.lookup i = some r ∧ r 0 = .ptr base ∧ r 5 = next

private theorem link {g : Rows 10} {i base parent victim : ℕ} {next w : Word}
    {before : Row} {j : Fin 10} (rd : g.lookup parent = some before)
    (target : before j = .ptr victim) (field : j ≠ 5) (live : victim ∈ h)
    (old : Keeps h g i base next) :
    Keeps h (g.insert parent (Function.update before j w)) i base next := by
  intro miss
  obtain ⟨r,lk,x,y⟩ := old miss
  by_cases e : i = parent
  · subst i
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    have nz : j ≠ 0 := by
      intro eq
      rw [eq,x] at target
      exact miss ((Word.ptr.inj target).symm ▸ live)
    exact ⟨_,Finmap.lookup_insert _,(Function.update_of_ne nz.symm ..).trans x,
      (Function.update_of_ne field.symm ..).trans y⟩
  exact ⟨r,(Finmap.lookup_insert_of_ne _ e).trans lk,x,y⟩

theorem cross_keeps {i base : ℕ} {next : Word} (z : Twin a b h)
    (fa : a.field ≠ 5) (fb : b.field ≠ 5) (old : Keeps h h i base next) :
    Keeps h (crossed a b h) i base next := by
  let g := (h.insert a.victim (survivor a b)).insert b.victim (retiring a b)
  have kept : Keeps h g i base next := by
    intro miss
    obtain ⟨r,lk,x,y⟩ := old miss
    by_cases eb : i = b.victim
    · subst i
      obtain rfl := Option.some.inj (z.other.victim.symm.trans lk)
      exact ⟨_,Finmap.lookup_insert _,by simp [retiring,x],by simp [retiring,y]⟩
    rw [show g.lookup i = _ from Finmap.lookup_insert_of_ne _ eb]
    by_cases ea : i = a.victim
    · subst i
      obtain rfl := Option.some.inj (z.edited.victim.symm.trans lk)
      exact ⟨_,Finmap.lookup_insert _,by simp [survivor,x],by simp [survivor,y]⟩
    exact ⟨r,(Finmap.lookup_insert_of_ne _ ea).trans lk,x,y⟩
  have rd : g.lookup b.parent = some b.before := by
    simp [g,z.right,z.other.left,z.other.parent]
  have first : Keeps h (g.insert b.parent (otherParent a b)) i base next :=
    link rd z.other.target fb (Finmap.mem_of_lookup_eq_some z.other.victim) kept
  have read : (g.insert b.parent (otherParent a b)).lookup a.parent =
      some (editedParent a b) := by
    by_cases eq : a.parent = b.parent
    · rw [editedParent,ite_eq_left eq,eq,Finmap.lookup_insert]
    simp [g,editedParent,eq,z.left,z.edited.left,z.edited.parent]
  have target : editedParent a b a.field = .ptr a.victim := by
    by_cases eq : a.parent = b.parent
    · have same := z.edited.parent
      rw [eq,z.other.parent] at same
      rw [editedParent,ite_eq_left eq,otherParent,Function.update_of_ne (z.slot eq),
        Option.some.inj same,z.edited.target]
    rw [editedParent,ite_eq_right eq,z.edited.target]
  exact link read target fa (Finmap.mem_of_lookup_eq_some z.edited.victim) first

theorem splice_keeps {d : Directory} {side : Bool} {L : List Point} {g : Rows 10}
    {xs : List Cell} {s : Mem} {i base : ℕ} {next : Word}
    (z : a.Stored h) (res : Result d side L a h f g xs s)
    (field : a.field ≠ 5) (nv : i ≠ a.victim) (nc : i ≠ a.cache)
    (old : Keeps h h i base next) : Keeps h (g ∪ a.after h xs) i base next := by
  intro miss
  obtain ⟨r,lk,x,y⟩ := old miss
  have away : i ∉ g := fun m => res.fresh _ m (Finmap.mem_of_lookup_eq_some lk)
  rw [Finmap.lookup_union_right away]
  by_cases e : i = a.parent
  · obtain ⟨v,rd,u,w⟩ := link (w:=first xs (a.old 1)) z.parent z.target field
      (Finmap.mem_of_lookup_eq_some z.victim) old miss
    rw [e,Finmap.lookup_insert] at rd
    exact ⟨v,by rw [e,Cut.after,Finmap.lookup_insert,rd],u,w⟩
  exact ⟨r,by rw [Cut.after,Finmap.lookup_insert_of_ne _ e,Finmap.lookup_erase_ne nv,
    Finmap.lookup_erase_ne nc,lk],x,y⟩

end DCH.Unified.Merger.MergerReplaceCycle.Shared
