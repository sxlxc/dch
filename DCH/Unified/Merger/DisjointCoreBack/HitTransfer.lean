module
public import DCH.Unified.Merger.DisjointCoreBack.HitBalance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.HitBalance
open DisjointCore
open scoped Classical

variable {x y : Data} {tab nextTab : IncidentTable} {I : DCH.Merger.Inputs}
  {H : Finset Point} {u : Point → ℕ}

def pairs (x : Data) (d : Bool) := (hitList (x.archive (!d)) anyPair).length
def occupied (x : Data) (tab : IncidentTable) (d : Bool) :=
  ∑ i ∈ slots x d, (entries tab i).read.length

/-- Every incoming core already accounts for both ends separately. -/
theorem Complete.of_logical (l : Logical x I H u) (hits : HitIndex x tab) : Complete x tab := by
  intro d
  have one (s : SiteData) (m : s ∈ x.archive (!d)) (b : BoundRec) (n : b ∈ [s.lo,s.hi]) :
      unitHit b anyPair ≤ ∑ i ∈ slots x d, unitHit b (edge x d i) := by
    by_cases found : b.hits anyPair
    · obtain ⟨k,r,o,v,p,w,q,_⟩ := found
      have rel := l.oriented _ _ m _ n k _ o _ p _ q
      rw [Bool.not_not] at rel
      have get : ∃ i ∈ slots x d, edge x d i v w := by
        rcases rel with h|⟨c,mc,e,f⟩
        · have mv : v ∈ x.lane d := by obtain ⟨_,_,eq⟩ := h.2;simp [eq]
          exact ⟨.inl v,by simp [slots,mv],h⟩
        exact ⟨.inr c,by simp [slots,mc],e.symm,f.symm⟩
      obtain ⟨i,mi,e⟩ := get
      have yes : b.hits (edge x d i) := ⟨k,r,o,v,p,w,q,e⟩
      apply le_trans _ (Finset.single_le_sum (f:=fun j => unitHit b (edge x d j))
        (fun _ _ => Nat.zero_le _) mi)
      simp [unitHit,yes];split <;> decide
    simp [unitHit,found]
  have count (ss : List SiteData) (sub : ss ⊆ x.archive (!d)) :
      (hitList ss anyPair).length ≤ ∑ i ∈ slots x d, (hitList ss (edge x d i)).length := by
    induction ss with
    | nil => simp [hitList]
    | cons s ss ih =>
      simp only [add,Finset.sum_add_distrib]
      exact Nat.add_le_add (Nat.add_le_add (one _ (sub List.mem_cons_self) _ (by simp))
        (one _ (sub List.mem_cons_self) _ (by simp))) (ih (fun _ n => sub (.tail _ n)))
  apply (count _ (List.Subset.refl _)).trans
  apply le_of_eq
  apply Finset.sum_congr rfl
  rintro (v|c) m
  · exact (hits.segment d v (by simpa [slots] using m)).length_eq.symm
  exact (hits.shortcut d c (by simpa [slots] using m)).length_eq.symm

/-- It suffices to account for changes in slot occupancy. No rescan of
the retained rows is part of the machine routine. -/
theorem Complete.transfer (l : Logical x I H u) (hits : HitIndex x tab)
    (delta : ∀ d, pairs y d + occupied x tab d ≤ pairs x d + occupied y nextTab d) :
    Complete y nextTab := by
  intro d
  have old : pairs x d ≤ occupied x tab d := Complete.of_logical l hits d
  have change := delta d
  change pairs y d ≤ occupied y nextTab d
  omega

end DCH.Unified.Merger.DisjointCoreBack.HitBalance
