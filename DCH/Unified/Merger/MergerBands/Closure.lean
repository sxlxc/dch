module

public import DCH.Unified.Merger.MergerBands.Attach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

theorem Blocks.front {h : Row} {ls : List Slot} {g : Rows 10} (data : Blocks h ls g)
    {i f : Fin 10} {j : ℕ} (slot : (i,f) ∈ ls) (ptr : h i = .ptr j) : j ∈ g.keys := by
  induction data with
  | nil => contradiction
  | @cons a b _ x y ads _ _ _ spine _ ih =>
    rw [Finmap.keys_union,Finset.mem_union]
    rcases List.mem_cons.mp slot with eq|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      cases ads with
      | nil => change h i = .nil at spine; simp [spine] at ptr
      | cons k ks =>
        obtain ⟨p,r,l,_⟩ := spine
        obtain rfl := Word.ptr.inj (p.symm.trans ptr)
        exact .inl (Finmap.mem_of_lookup_eq_some l)
    exact .inr (ih m)

namespace Init

theorem attached_closed {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base extra : Rows 10} {h old : Row} (src : Sources d root I loc base)
    (lk : base.lookup root = some old) (data : Blocks h fields extra)
    (safe : ∀ i r, extra.lookup i = some r → ∀ f : Fin 10, ∀ j, r f = .ptr j →
      j ∈ base.keys ∪ extra.keys ∨ ∃ p ∈ I.points, j = d.base p) :
    let owned := (base ∪ extra).insert root (set old h)
    ∀ i r, owned.lookup i = some r → ∀ f : Fin 10, ∀ j, r f = .ptr j →
      j ∈ owned.keys ∨ ∃ p ∈ I.points, j = d.base p := by
  intro owned i r rd f j ptr
  have root' : root ∈ base.keys := Finmap.mem_of_lookup_eq_some lk
  rw [show owned.keys = base.keys ∪ extra.keys by
    rw [keys_insert_eq,Finmap.keys_union,Finset.insert_eq_of_mem (Finset.mem_union_left _ root')]]
  have src' (i v) (l : base.lookup i = some v) (p : v f = .ptr j) :=
    (src.closed_ptrs i v l f j p).imp_left (fun m => Finset.mem_union_left extra.keys m)
  unfold owned at rd
  by_cases e : i = root
  · subst i
    rw [Finmap.lookup_insert] at rd
    obtain rfl := Option.some.inj rd
    by_cases low : f.val < 3
    · apply src' root old lk
      fin_cases f <;> simp [set] at ptr low ⊢ <;> assumption
    have slot : ∃ k, (f,k) ∈ fields ∧ h f = .ptr j := by
      fin_cases f <;> simp [fields,set] at ptr low ⊢ <;> assumption
    obtain ⟨k,m,p⟩ := slot
    exact .inl (Finset.mem_union_right _ (data.front m p))
  rw [Finmap.lookup_insert_of_ne _ e] at rd
  by_cases m : i ∈ base
  · rw [Finmap.lookup_union_left m] at rd
    exact src' i r rd ptr
  rw [Finmap.lookup_union_right m] at rd
  exact safe i r rd f j ptr

theorem attached_locators {d : Directory} {I : Inputs} {root : ℕ} {loc : LocatorTable}
    {base extra : Rows 10} {h old : Row} (src : Sources d root I loc base)
    (lk : base.lookup root = some old) :
    ∀ q ∈ I.visible, ∃ r, ((base ∪ extra).insert root (set old h)).lookup (loc.locate q) = some r ∧
      r 0 = .ptr (d.base q) := by
  intro q m
  obtain ⟨r,l,k⟩ := src.locator_base q m
  by_cases e : loc.locate q = root
  · rw [e] at l ⊢
    obtain rfl := Option.some.inj (l.symm.trans lk)
    exact ⟨_,Finmap.lookup_insert _,by simp [set,k]⟩
  exact ⟨r,by rw [Finmap.lookup_insert_of_ne _ e,Finmap.lookup_union_left
    (Finmap.mem_of_lookup_eq_some l),l],k⟩

end Init
end DCH.Unified.Merger.MergerBands
