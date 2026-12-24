module

public import DCH.Merger.StartPosition
import Mathlib.Tactic

/-! # Restricting the saved point-pair table to an event's chain views -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

namespace BypassTable
variable {S : Finset Point} (A : SearchChain S)

/-- A point has at most one represented position on an immutable
view. The semantic inverse describes the index stored by its locator. -/
def locate (p : Point) : Option ℕ :=
  if h : ∃ i < A.length, (A.node i).point = p then some h.choose else none

theorem locate_iff {p : Point} {i : ℕ} : locate A p = some i ↔ i < A.length ∧ (A.node i).point = p := by
  unfold locate
  split
  next h =>
    obtain ⟨len,eq⟩ := h.choose_spec
    simp only [Option.some.injEq]
    refine ⟨fun same => same ▸ ⟨len,eq⟩,?_⟩
    rintro ⟨hi,ei⟩
    rcases lt_trichotomy h.choose i with lt | same | gt
    · exact ((A.ordered _ len i hi).mp lt).ne.elim (congrArg Prod.fst (eq.trans ei.symm))
    · exact same
    · exact ((A.ordered i hi _ len).mp gt).ne.elim (congrArg Prod.fst (ei.trans eq.symm))
  next h => simp only [reduceCtorEq,false_iff]; exact fun yes => h ⟨i,yes⟩

def keyOfPair (p : Point × Point) : Option Key := do
  let i ← locate A p.1
  let j ← locate A p.2
  return (i,j)

theorem keyOfPair_iff (p : Point × Point) (k : Key) : keyOfPair A p = some k ↔
    k.1 < A.length ∧ k.2 < A.length ∧ ((A.node k.1).point,(A.node k.2).point) = p := by
  obtain ⟨s,t⟩ := p
  obtain ⟨i,j⟩ := k
  change ((locate A s).bind (fun m => (locate A t).bind (fun n => some (m,n)))) = some (i,j) ↔ _
  simp only [Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq,locate_iff]
  grind

def restrictPairs (P : Finset (Point × Point)) : Finset Key := (P.image (keyOfPair A)).eraseNone

@[simp] theorem mem_restrictPairs {P : Finset (Point × Point)} {i j : ℕ} :
    (i,j) ∈ restrictPairs A P ↔ i < A.length ∧ j < A.length ∧ ((A.node i).point,(A.node j).point) ∈ P := by
  simp only [restrictPairs,Finset.mem_eraseNone,Finset.mem_image,keyOfPair_iff]
  grind

theorem restrictPairs_card (P : Finset (Point × Point)) : (restrictPairs A P).card ≤ P.card :=
  (Finset.card_eraseNone_le _).trans Finset.card_image_le

def GeometricallySeparated (P : Finset (Point × Point)) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
    max a.1.1 a.2.1 ≤ min b.1.1 b.2.1 ∨ max b.1.1 b.2.1 ≤ min a.1.1 a.2.1

theorem separated_restriction {P : Finset (Point × Point)} (h : GeometricallySeparated P) :
    Separated (restrictPairs A P) := by
  let point := fun (k : Key) => ((A.node k.1).point,(A.node k.2).point)
  have order {i j : ℕ} (hi : i < A.length) (hj : j < A.length) (ix : (A.node i).point.1 ≤ (A.node j).point.1) :
      i ≤ j := le_of_not_gt (fun lt => ix.not_gt ((A.ordered _ hj _ hi).mp lt))
  intro a ha b hb diff
  obtain ⟨ai,aj,ap⟩ := (mem_restrictPairs A).mp ha
  obtain ⟨bi,bj,bp⟩ := (mem_restrictPairs A).mp hb
  have ne : point a ≠ point b := by
    intro eq
    have k₁ := congrArg Prod.fst eq
    have k₂ := congrArg Prod.snd eq
    exact diff (Prod.ext ((order ai bi (congrArg Prod.fst k₁).le).antisymm (order bi ai (congrArg Prod.fst k₁).ge))
      ((order aj bj (congrArg Prod.fst k₂).le).antisymm (order bj aj (congrArg Prod.fst k₂).ge)))
  have translate {u v : Key} (ui : u.1 < A.length) (uj : u.2 < A.length) (vi : v.1 < A.length) (vj : v.2 < A.length)
      (gap : max (point u).1.1 (point u).2.1 ≤ min (point v).1.1 (point v).2.1) :
      max u.1 u.2 ≤ min v.1 v.2 := by
    obtain ⟨il,jl⟩ := max_le_iff.mp gap
    obtain ⟨ii,ij⟩ := le_min_iff.mp il
    obtain ⟨ji,jj⟩ := le_min_iff.mp jl
    exact max_le (le_min (order ui vi ii) (order ui vj ij)) (le_min (order uj vi ji) (order uj vj jj))
  exact (h (point a) ap (point b) bp ne).imp (translate ai aj bi bj) (translate bi bj ai aj)

theorem restrict_lookup {P : Finset (Point × Point)} {i j : ℕ} {dir : Bool}
    (h : lookup (restrictPairs A P) i dir = some j) :
    i < A.length ∧ j < A.length ∧ ((A.node i).point,(A.node j).point) ∈ P :=
  (mem_restrictPairs A).mp (lookup_mem h).1

/-- Both restricted lookups refer to original directed point pairs in
the bounded global table. Their jump intervals may overlap on different
input sides. -/
theorem uses_restricted (s : ExecutedSearch) (P : Finset (Point × Point))
    (L R : Finset (Point × Point)) (lp : L ⊆ P) (rp : R ⊆ P)
    (left : s.jumps false = lookup (restrictPairs s.A L))
    (right : s.jumps true = lookup (restrictPairs s.B R)) : s.UsesTable P := by
  intro axis i dir j hit
  cases axis
  · rw [left] at hit
    exact lp (restrict_lookup s.A hit).2.2
  · rw [right] at hit
    exact rp (restrict_lookup s.B hit).2.2

end BypassTable
end DCH.Merger
