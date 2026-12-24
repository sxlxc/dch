module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinBoard
import Mathlib.Tactic



@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace OpenPin
open PinUndo PinCourse DisjointCoreBack.Hull GraphRows
open FingerTree24Mut (Step)

variable {x : Data} {h g k u f : Heap} {v : Loc} {vs : List Loc}
  {i : ℕ} {row : Row} {east : Bool} {m : Bank} {a b p : Word}


theorem erase_twice (a b : Word) (r : Row) : erase a b (erase a b r) = erase a b r := by
  by_cases hit : r 8 = a ∨ r 8 = b
  · rw [show erase a b r = Function.update r 8 .nil by simp [erase,hit]]
    simp [erase]
  simp [erase,hit]

theorem next_lookup (rd : h.lookup i = some row) :
    (next v a b h).lookup i = some (if i = v.cache then erase a b row else row) := by
  by_cases eq : i = v.cache
  · subst i
    rw [next_at rd,Finmap.lookup_insert,ite_eq_left rfl]
  rw [ite_eq_right eq,next]
  split
  · exact rd
  exact (Finmap.lookup_insert_of_ne _ eq).trans rd

theorem apply_lookup (vs : List Loc) (a b : Word) (rd : h.lookup i = some row) :
    (applyAll vs a b h).lookup i =
      some (if i ∈ vs.map Loc.cache then erase a b row else row) := by
  induction vs generalizing h row with
  | nil => simpa [applyAll] using rd
  | cons v vs ih =>
    change (applyAll vs a b (next v a b h)).lookup i = _
    rw [ih (next_lookup rd)]
    by_cases eq : i = v.cache
    · simp [eq,erase_twice]
    simp [eq]

theorem after_lookup (vs : List Loc) (a b : Word) (rd : h.lookup i = some row) :
    (after vs a b h).lookup i =
      some (if i ∈ (vs.take capacity).map Loc.cache then erase a b row else row) :=
  apply_lookup _ _ _ rd

def Wiped (h g : Heap) (ys : List SiteData) :=
  ∀ i r, h.lookup i = some r → ∃ s, g.lookup i = some s ∧
    (s = r ∨ s 8 = .nil ∧ ∃ y ∈ ys, r 8 = .ptr y.addr)

theorem Wiped.append {ys zs : List SiteData} (a : Wiped h g ys) (b : Wiped g k zs) :
    Wiped h k (ys ++ zs) := by
  intro i r rd
  obtain ⟨s,m,one⟩ := a i r rd
  obtain ⟨t,n,two⟩ := b i s m
  refine ⟨_,n,?_⟩
  simp only [List.mem_append]
  rcases one with rfl | ⟨nil,y,mem,tag⟩
  · rcases two with rfl | ⟨nil,z,mem,tag⟩
    · exact .inl rfl
    exact .inr ⟨nil,z,.inr mem,tag⟩
  rcases two with rfl | ⟨_,_,_,e⟩
  · exact .inr ⟨nil,y,.inl mem,tag⟩
  simp [nil] at e

theorem wipe {ys : List SiteData} (vs : List Loc)
    (valid : (a = .nil ∨ ∃ y ∈ ys, a = .ptr y.addr) ∧ (b = .nil ∨ ∃ y ∈ ys, b = .ptr y.addr)) :
    Wiped h (after vs a b h) ys := by
  intro i r rd
  refine ⟨_,after_lookup vs a b rd,?_⟩
  by_cases nil : r 8 = .nil
  · have eq : erase a b r = r := by
      unfold erase
      split
      · rw [←nil,Function.update_eq_self]
      rfl
    simp [eq]
  split
  · unfold erase
    split
    · right
      refine ⟨by simp,?_⟩
      rcases ‹r 8 = a ∨ r 8 = b› with rfl | rfl
      · exact valid.1.resolve_left nil
      exact valid.2.resolve_left nil
    exact .inl rfl
  exact .inl rfl

theorem cleared {j : ℕ} (rd : h.lookup i = some row) (hit : i ∈ (vs.take capacity).map Loc.cache)
    (tag : .ptr j = a ∨ .ptr j = b) {s : Row} (out : (after vs a b h).lookup i = some s) :
    s 8 ≠ .ptr j := by
  rw [after_lookup vs a b rd,ite_eq_left hit] at out
  cases Option.some.inj out
  unfold erase
  split
  · simp
  intro e
  exact ‹¬_› (by rwa [e])

end OpenPin
end DCH.Unified.Merger.PhysMergerFinal.Finish
