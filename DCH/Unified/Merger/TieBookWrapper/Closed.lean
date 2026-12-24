module
public import DCH.Unified.Merger.TieBookWrapper.Rep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

theorem ptrOpt {n : Option ℕ} {j : ℕ} (e : optPtr n = .ptr j) : n = some j := by
  cases n with
  | none => contradiction
  | some i => exact congrArg some (Word.ptr.inj e)

theorem Rep.closed {M : DisjointPaddedMerger} {d : Directory} {dir k : ℕ} {I : Inputs}
    {loc : LocatorTable} {h : Heap} (rep : Rep M d dir I loc k h) :
    ∀ i row, h.lookup i = some row → ∀ f : Fin 10, ∀ j, row f = .ptr j →
      j ∈ h.keys ∨ ∃ q ∈ I.points, j = d.base q := by
  obtain ⟨r,H,u,c,b,w,_,core,book,_,_,rfl⟩ := rep.parts
  obtain ⟨xs,dll,rfl,m⟩ := book
  intro i row l f j eq
  rw [keys_insert_eq,Finset.mem_insert,Finmap.keys_union,Finset.mem_union]
  by_cases e : i = dir
  · subst i
    rw [Finmap.lookup_insert] at l
    obtain rfl := Option.some.inj l
    left;right
    fin_cases f <;> try contradiction
    · obtain rfl := (show r = j from Word.ptr.inj eq)
      exact .inl (M.root_mem core)
    right
    rw [dll.keys_eq.1,List.mem_toFinset]
    exact List.mem_of_mem_head? (by rw [List.head?_map];exact ptrOpt eq)
  rw [Finmap.lookup_insert_of_ne _ e] at l
  by_cases mc : i ∈ c
  · rw [Finmap.lookup_union_left mc] at l
    exact (M.closed_ptrs core i row l f j eq).imp_left (fun x => .inr (.inl x))
  rw [Finmap.lookup_union_right mc] at l
  obtain ⟨p,n,z,mem,rfl,hn,hz⟩ := dll.lookup_mem l
  have mp := Tie.Book.mem_scope.mp ((m _ _).mp mem).1
  fin_cases f <;> try contradiction
  · exact .inr ⟨p,Tie.visible_point mp,(Word.ptr.inj eq).symm⟩
  · obtain ⟨_,lk,_⟩ := M.locator_base core p mp
    obtain rfl := (show u p = j from Word.ptr.inj eq)
    exact .inl (.inr (.inl (Finmap.mem_of_lookup_eq_some lk)))
  · have e : z = some j := ptrOpt eq
    exact .inl (.inr (.inr ((hz j e).resolve_right (by rw [e];simp))))
  exact .inl (.inr (.inr (hn j (ptrOpt eq))))

end DCH.Unified.Merger.TieBookWrapper
