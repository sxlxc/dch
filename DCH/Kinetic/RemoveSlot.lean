module

public import DCH.Kinetic.LayerCredit

/-! Set decompositions used to remove one live line by its block handle.
All actual records outside the handle retain their previous contents. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild

def outsider {h} (rs : List (Route h)) (r : Route h) := rs.filter (· ≠ r)

theorem remove_parts {K h} (P : Primary K) (blocks : Cache K h) (c : Cache (Option Record) h) (rs : List (Route h))
    (r : Route h) (member : r ∈ rs) (nd : rs.Nodup) (apart : Apart P (rs.map blocks.get))
    (t : ℝ) (ok : ∀ i, SeekOK (P.lines (blocks.get i)) t (c.get i)) :
    let other := outsider rs r
    blockUnion P (rs.map blocks.get) = P.lines (blocks.get r) ∪ blockUnion P (other.map blocks.get) ∧
      Disjoint (P.lines (blocks.get r)) (blockUnion P (other.map blocks.get)) ∧
      entriesAt c rs = entrySet (c.get r) ∪ entriesAt c other ∧
      entriesAt c other ⊆ blockUnion P (other.map blocks.get) ∧
      (entriesAt c other).card+1 ≤ rs.length := by
  let other := outsider rs r
  have rel : (r::other).Perm rs := by
    have hf : other = rs.erase r := (List.Nodup.erase_eq_filter nd r).symm
    rw [hf]; exact (List.perm_cons_erase member).symm
  have disj (i j : Route h) (mi : i ∈ rs) (mj : j ∈ rs) (ne : i ≠ j) :
      Disjoint (P.lines (blocks.get i)) (P.lines (blocks.get j)) := by
    unfold Apart at apart
    rw [List.pairwise_map] at apart
    clear rel other nd member
    induction rs with
    | nil => simp at mi
    | cons a rs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
      rcases List.mem_cons.mp mi with ha|ha <;> rcases List.mem_cons.mp mj with hb|hb
      · exact False.elim (ne (ha.trans hb.symm))
      · exact ha ▸ head _ hb
      · exact hb ▸ (head _ ha).symm
      · exact ih tail ha hb
  have entry_split : entriesAt c rs = entrySet (c.get r) ∪ entriesAt c other := by
    ext p; simp only [mem_entries,Finset.mem_union]
    constructor
    · rintro ⟨i,hi,hm⟩; rcases List.mem_cons.mp (rel.mem_iff.mpr hi) with eq|ht
      · exact Or.inl (eq ▸ hm)
      · exact Or.inr ⟨i,ht,hm⟩
    · rintro (hm|⟨i,ht,hm⟩)
      · exact ⟨r,member,hm⟩
      · exact ⟨i,rel.mem_iff.mp (by simp [ht]),hm⟩
  have sets (as bs : List K) (eq : as.Perm bs) : blockUnion P as = blockUnion P bs := by
    ext p; rw [mem_blockUnion,mem_blockUnion]; exact exists_congr (fun k => and_congr_left fun _ => eq.mem_iff)
  refine ⟨(sets _ _ (rel.map blocks.get)).symm,?_,entry_split,entries_supported P _ _ _ ok _,?_⟩
  · apply Finset.disjoint_left.mpr
    intro p hp hx
    obtain ⟨k,hk,hm⟩ := (mem_blockUnion ..).1 hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hin,hne⟩ := List.mem_filter.mp hi
    exact Finset.disjoint_left.mp (disj r i member hin (Ne.symm (of_decide_eq_true hne))) hp hm
  · have len : other.length+1 = rs.length := rel.length_eq
    exact len ▸ Nat.add_le_add_right (entries_count ..) 1

end DCH.Kinetic
