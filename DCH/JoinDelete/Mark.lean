module

public import DCH.JoinDelete.Join
import Mathlib.Tactic

/-! Marking a base record releases credit even if the tree is unbalanced.
Only its unique owning leaf incurs the extra reserve for future purging.
This change of bits requires no walk along the owner's path. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

def markBit (live : Point → Bool) (p q : Point) : Bool := if q = p then false else live q

private theorem count_mark (live : Point → Bool) (p : Point) (L : List Point) (nd : L.Nodup)
    (alive : live p = true) :
    liveCount (markBit live p) L = liveCount live L - (if p ∈ L then 1 else 0) ∧
    deadCount (markBit live p) L = deadCount live L + (if p ∈ L then 1 else 0) := by
  induction L with
  | nil => simp [liveCount,deadCount]
  | cons x xs ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨a,b⟩ := ih tail
    by_cases eq : x = p
    · subst x
      simp [liveCount,deadCount,markBit,alive,out] at *
      omega
    · cases h : live x <;> simp [liveCount,deadCount,markBit,eq,h,Ne.symm eq] at * <;> omega

theorem levelCredit_mark (live : Point → Bool) (p : Point) (S : Finset Point) (alive : live p = true) :
    levelCredit (markBit live p) S = levelCredit live S -
      (if p ∈ S ∧ p ∉ vertexFinset S then 8 else 0) := by
  have eq : S.filter (fun x => markBit live p x = true) = (S.filter (fun x => live x = true)).erase p := by
    ext q
    by_cases h : q = p <;> simp [h,markBit]
  have nd : (UpperChain S).Nodup := (upperChain_increasing S).imp fun h e => h.ne (congrArg Prod.fst e)
  obtain ⟨a,b⟩ := count_mark live p (UpperChain S) nd alive
  unfold levelCredit
  rw [eq,a,b]
  by_cases h : p ∈ S
  · have present : p ∈ S.filter (fun x => live x = true) := mem_filter.mpr ⟨h,alive⟩
    have card := card_erase_add_one present
    by_cases hv : p ∈ vertexFinset S
    · simp [h,mem_upperChain.mpr (mem_vertexFinset.mp hv),hv]; omega
    · have hn : p ∉ UpperChain S := fun hx => hv (mem_vertexFinset.mpr (mem_upperChain.mp hx))
      simp [h,hn,hv]; omega
  ·
    have nor : p ∉ UpperChain S := fun hh => h (upperVertices_subset _ (mem_upperChain.mp hh))
    simp [h,nor]

/-- Uniform mark cost over the whole tree. A single base flag is shared by
all occurrences of the point and by its owning leaf. -/
theorem mark_bound {σ} (rep : σ → Inputs → LocatorTable → Prop) (t : Node σ) (ok : t.Valid rep)
    (live : Point → Bool) (p : Point) (alive : live p = true) :
    t.credit (markBit live p) ≤ t.credit live + (if p ∈ t.store then 4 else 0) := by
  induction t with
  | leaf L =>
    have sorted := upperChain_increasing L.toFinset
    rw [←ok] at sorted
    obtain ⟨a,b⟩ := count_mark live p L (sorted.imp fun h e => h.ne (congrArg Prod.fst e)) alive
    simp only [Node.credit,leafCredit,Node.store,levelCredit_mark _ _ _ alive,a,b,List.mem_toFinset]
    split_ifs <;> omega
  | fork a b m loc il ir =>
    obtain ⟨oa,ob,dis,_⟩ := ok
    have h₁ := il oa
    have h₂ := ir ob
    simp only [Node.credit,Node.store,levelCredit_mark _ _ _ alive,mem_union]
    have sep : p ∈ a.store → p ∉ b.store := fun h => disjoint_left.mp dis h
    have counts : (if p ∈ a.store then (4:ℤ) else 0) + (if p ∈ b.store then (4:ℤ) else 0) ≤
        (if p ∈ a.store ∨ p ∈ b.store then 4 else 0) := by
      by_cases l : p ∈ a.store <;> by_cases r : p ∈ b.store <;> simp_all
    have nonneg : (0:ℤ) ≤ (if (p ∈ a.store ∨ p ∈ b.store) ∧ p ∉ vertexFinset (a.store ∪ b.store)
        then 8 else 0) := by positivity
    omega

end DCH.JoinDelete
