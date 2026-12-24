module

public import DCH.Merger.HiddenUpdate
import Mathlib.Tactic

/-! Updating the tangent fingers after replacing on the base side of a
singleton merger. A shrinking union preserves all surviving visible
vertices, so the new tangency is either the retained old tangency, the
previous visible record when it was deleted, or a newly reported input.
-/

@[expose] public section

namespace DCH.Merger

/-- Unlike the bracketing fingers, these fingers look only at visible base
vertices and use strict abscissas on either side of the singleton. -/
def Fingers.Tangencies (f : Fingers) (V : Finset Point) (α : ℝ) : Prop :=
  (match f.left with
    | none => ∀ q ∈ V, α ≤ q.1
    | some l => l ∈ V ∧ l.1 < α ∧ ∀ q ∈ V, q.1 < α → q.1 ≤ l.1) ∧
  (match f.right with
    | none => ∀ q ∈ V, q.1 ≤ α
    | some r => r ∈ V ∧ α < r.1 ∧ ∀ q ∈ V, α < q.1 → r.1 ≤ q.1)

noncomputable def Fingers.addContact (f : Fingers) (α : ℝ) (p : Point) : Fingers :=
  if p.1 < α then
    {f with left := match f.left with
      | none => some p
      | some l => if l.1 < p.1 then some p else some l}
  else if α < p.1 then
    {f with right := match f.right with
      | none => some p
      | some r => if p.1 < r.1 then some p else some r}
  else f

theorem Fingers.addContact_valid {f : Fingers} {V : Finset Point} {α : ℝ}
    (h : f.Tangencies V α) (p : Point) : (f.addContact α p).Tangencies (insert p V) α := by
  obtain ⟨hL,hR⟩ := h
  constructor
  · cases he : f.left <;> simp [he] at hL
    all_goals simp [Fingers.addContact,he]
    all_goals split_ifs <;> simp_all <;> grind
  · cases he : f.right <;> simp [he] at hR
    all_goals simp [Fingers.addContact,he]
    all_goals split_ifs <;> simp_all <;> grind

noncomputable def Fingers.addContacts (f : Fingers) (α : ℝ) : List Point → Fingers × ℕ
  | [] => (f,0)
  | p::rest =>
    let (result,visits) := (f.addContact α p).addContacts α rest
    (result,visits+1)

theorem Fingers.addContacts_valid {f : Fingers} {V : Finset Point} {α : ℝ}
    (h : f.Tangencies V α) (L : List Point) :
    ((f.addContacts α L).1).Tangencies (V ∪ L.toFinset) α ∧ (f.addContacts α L).2 = L.length := by
  induction L generalizing f V with
  | nil => simpa [addContacts] using h
  | cons p tail ih =>
    obtain ⟨hr,hk⟩ := ih (Fingers.addContact_valid h p)
    simpa [addContacts,hk] using hr

theorem Fingers.removeContact_valid {f : Fingers} {s : Siblings} {V : Finset Point}
    {p : Point} {α : ℝ} (h : f.Tangencies V α) (hs : s.Valid V p)
    (distinct : Set.InjOn Prod.fst (↑V : Set Point)) (hp : p ∈ V) :
    (f.remove s p).Tangencies (V.erase p) α := by
  have unique (q : Point) (hq : q ∈ V) (he : q.1 = p.1) : q = p := distinct hq hp he
  obtain ⟨hL,hR⟩ := h
  obtain ⟨hprev,hnext⟩ := hs
  constructor
  · by_cases he : f.left = some p
    · rw [he] at hL
      simp only [Fingers.remove,he,↓reduceIte]
      cases h₁ : s.prev <;> rw [h₁] at hprev
      · intro q hq
        obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
        exact le_of_not_gt (fun hx => (hprev _ hq hne).not_ge (hL.2.2 _ hq hx))
      · rename_i l
        obtain ⟨hl,hlp,hm⟩ := hprev
        refine ⟨Finset.mem_erase.mpr ⟨fun eq => hlp.ne (congrArg Prod.fst eq),hl⟩,
          hlp.trans hL.2.1,?_⟩
        intro q hq hqa
        obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
        exact hm _ hq (lt_of_le_of_ne (hL.2.2 _ hq hqa) (fun eq => hne (unique _ hq eq)))
    · simp only [Fingers.remove,he,↓reduceIte]
      cases h₁ : f.left <;> rw [h₁] at hL he
      · exact fun q hq => hL _ (Finset.mem_of_mem_erase hq)
      · rename_i l
        exact ⟨Finset.mem_erase.mpr ⟨fun eq => he (congrArg some eq),hL.1⟩,hL.2.1,
          fun q hq => hL.2.2 q (Finset.mem_of_mem_erase hq)⟩
  · by_cases he : f.right = some p
    · rw [he] at hR
      simp only [Fingers.remove,he,↓reduceIte]
      cases h₁ : s.next <;> rw [h₁] at hnext
      · intro q hq
        obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
        exact le_of_not_gt (fun hx => (hnext _ hq hne).not_ge (hR.2.2 _ hq hx))
      · rename_i r
        obtain ⟨hr,hpr,hm⟩ := hnext
        refine ⟨Finset.mem_erase.mpr ⟨fun eq => hpr.ne' (congrArg Prod.fst eq),hr⟩,
          hR.2.1.trans hpr,?_⟩
        intro q hq haq
        obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
        exact hm _ hq (lt_of_le_of_ne (hR.2.2 _ hq haq) (fun eq => hne (unique _ hq eq.symm)))
    · simp only [Fingers.remove,he,↓reduceIte]
      cases h₁ : f.right <;> rw [h₁] at hR he
      · exact fun q hq => hR _ (Finset.mem_of_mem_erase hq)
      · rename_i r
        exact ⟨Finset.mem_erase.mpr ⟨fun eq => he (congrArg some eq),hR.1⟩,hR.2.1,
          fun q hq => hR.2.2 q (Finset.mem_of_mem_erase hq)⟩

/-- The post-update visible set equals the surviving visible set together
with its reported difference. This is the invariant which makes tangent
finger repair proportional to the actual output. -/
theorem update_tangencies {V V' : Finset Point} {p : Point} {f : Fingers} {s : Siblings} {α : ℝ}
    (h : f.Tangencies V α) (hs : s.Valid V p) (dist : Set.InjOn Prod.fst (↑V : Set Point))
    (old : p ∈ V) (removed : p ∉ V') (survive : V.erase p ⊆ V')
    (out : List Point) (reported : out.toFinset = V' \ V) :
    let repaired := (f.remove s p).addContacts α out
    repaired.1.Tangencies V' α ∧ repaired.2 = out.length := by
  have hv : V.erase p ∪ out.toFinset = V' := by
    rw [reported]
    ext q
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_sdiff]
    constructor
    · rintro (⟨hn,hq⟩ | ⟨hq,_⟩)
      · exact survive (Finset.mem_erase.mpr ⟨hn,hq⟩)
      · exact hq
    · intro hq
      by_cases hqV : q ∈ V
      · exact .inl ⟨fun he => removed (he ▸ hq),hqV⟩
      · exact .inr ⟨hq,hqV⟩
  rw [← hv]
  exact Fingers.addContacts_valid (Fingers.removeContact_valid h hs dist old) out

end DCH.Merger
