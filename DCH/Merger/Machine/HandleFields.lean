module

public import DCH.Merger.Machine.SharedOwnership
import Mathlib.Tactic

/-! Heap locality of union-handle edits and the source splice. Unrelated
locations and all protected fields retain their actual contents. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

theorem read_set_other (h : Storage) (a : ℕ) (j : Fin 9) (w : Word) (b : ℕ) (f : Fin 9)
    (ne : b≠a ∨ f≠j) :
    FingerTree.Code.read (setField h a j w) b f=FingerTree.Code.read h b f := by
  by_cases live : a∈h.keys
  · have diff : ¬ (b=a ∧ f=j) := fun e => ne.elim (· e.1) (· e.2)
    simp [set_read live,diff]
  · have empty := Finmap.lookup_eq_none.mpr (fun ha => live (Finmap.mem_keys.mpr ha))
    simp [setField,empty]

theorem read_linked {h : Storage} {root prev after xs} (b : ℕ) (f : Fin 9) (a : f≠1) (z : f≠8) :
    FingerTree.Code.read (linked h root prev after xs) b f=FingerTree.Code.read h b f := by
  unfold linked rightHeap leftHeap
  rw [read_set_other _ _ _ _ _ _ (.inr z),read_set_other _ _ _ _ _ _ (.inr a)]
  unfold tailHeap
  split
  · rfl
  · exact read_set_other _ _ _ _ _ _ (.inr a)

theorem splice_fields {m n : Memory} {d root old prev after xs} (done_ : Result d m n root old prev after xs)
    (b : ℕ) (f : Fin 9) (nf : f≠1 ∧ f≠8) (safe : b ∉ xs.map Cell.addr ∨ (f≠3 ∧ f≠4 ∧ f≠8)) :
    FingerTree.Code.read n.heap b f=FingerTree.Code.read m.heap b f := by
  obtain ⟨h,locality,_,hn⟩ := done_.written
  exact hn ▸ (read_linked b f nf.1 nf.2).trans (locality.field b f safe)

theorem header_survives {m n : Memory} {d root old prev after xs} (done_ : Result d m n root old prev after xs)
    {handle dir : ℕ} (parent : FingerTree.Code.read m.heap root 2=some (.ptr dir))
    (current : FingerTree.Code.read m.heap root 5=some (.ptr handle)) :
    FingerTree.Code.read n.heap root 2=some (.ptr dir) ∧ FingerTree.Code.read n.heap root 5=some (.ptr handle) :=
  ⟨(splice_fields done_ root 2 (by decide) (.inr (by decide))).trans parent,
    (splice_fields done_ root 5 (by decide) (.inr (by decide))).trans current⟩

theorem base_copy {h k : Storage} {c : Cell} (old : Base h c)
    (same : ∀ i : Fin 9, i=0 ∨ i=1 → FingerTree.Code.read k c.base i=FingerTree.Code.read h c.base i) : Base k c := by
  obtain ⟨r,lk,x,y⟩ := old
  have x' : FingerTree.Code.read k c.base 0=some (.scalar c.point.1) := by rw [same _ (by simp)]; simp [FingerTree.Code.read,lk,x]
  have y' : FingerTree.Code.read k c.base 1=some (.scalar c.point.2) := by rw [same _ (by simp)]; simp [FingerTree.Code.read,lk,y]
  obtain ⟨r',lk',hx⟩ := fetch x'
  exact ⟨_,lk',hx,by simpa [FingerTree.Code.read,lk'] using y'⟩

theorem hasRows_copy {h k : Storage} {p} {o : Owners} (rows : HasRows h p o)
    (keepShell : ∀ d c, o.atSide d=some c → FingerTree.Code.read k c.addr 0=FingerTree.Code.read h c.addr 0)
    (keepBase : ∀ d c, o.atSide d=some c → ∀ i : Fin 9, i=0 ∨ i=1 → FingerTree.Code.read k c.base i=FingerTree.Code.read h c.base i) :
    HasRows k p o := by
  intro d c present
  obtain ⟨pt,sh,base⟩ := rows d c present
  exact ⟨pt,(keepShell d c present).trans sh,base_copy base (keepBase d c present)⟩

theorem reconcile_valid {h : Storage} {handle old : ℕ} {o : Owners} {p : Point}
    (fields : Fields h handle old o) (rows : HasRows h p o) {c : Cell} (choice : preferred o old=some c)
    (distinct : ∀ d v, o.atSide d=some v → v.addr≠handle ∧ v.base≠handle) :
    Valid (resulting h handle (some c)) handle p c.base o := by
  let k := resulting h handle (some c)
  obtain ⟨r,lk,_⟩ := fetch fields.primary
  have live : handle∈h.keys := Finmap.mem_of_lookup_eq_some lk
  obtain ⟨d,hd⟩ := preferred_member choice
  exact ⟨⟨by simp [resulting,set_read live],fun b => (read_set_other _ _ _ _ _ _ (.inr (by cases b <;> decide))).trans (fields.shell b)⟩,
    ⟨d,c,hd,rfl⟩,hasRows_copy rows (fun b v hv => read_set_other _ _ _ _ _ _ (.inl (distinct b v hv).1))
      (fun b v hv _ _ => read_set_other _ _ _ _ _ _ (.inl (distinct b v hv).2))⟩

/-- The native reconciliation touches only the handle, including when it
is released. Every caller base owned by either current source survives. -/
theorem reconcile_preserves {h : Storage} {handle : ℕ} {chosen : Option Cell} {addr : ℕ} (ne : addr≠handle) (f : Fin 9) :
    FingerTree.Code.read (resulting h handle chosen) addr f=FingerTree.Code.read h addr f := by
  cases chosen with
  | none => simp [resulting,FingerTree.Code.read,Finmap.lookup_erase_ne ne]
  | some => exact read_set_other _ _ _ _ _ _ (.inl ne)

end DCH.Merger.Physical.SharedHandle
