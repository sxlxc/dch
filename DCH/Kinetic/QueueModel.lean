module

public import DCH.Kinetic.Routes

/-! The mathematical queue specification exists for arbitrary finite families
of cached answers. The query reads the physical tournament exclusively. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

def eventPair {ι : Type} (i : ι) : WithTop ℝ → Option (ℝ × ι)
  | ⊤ => none
  | (e : ℝ) => some (e,i)

theorem eventPair_some {ι : Type} (i j : ι) (e : ℝ) (v : WithTop ℝ) :
    eventPair i v = some (e,j) ↔ i = j ∧ v = ↑e := by
  cases v <;> simp [eventPair,and_comm]

def Queue.model {ι : Type} [Fintype ι] {B : ι → Finset Point} {t} (ans : ∀ i, RightAnswer (B i) t) : Queue B t := by
  classical
  let raw := Finset.univ.toList.filterMap (fun i => eventPair i (ans i).expires)
  let le (a b : ℝ × ι) := decide (a.1 ≤ b.1)
  let sort := raw.mergeSort le
  have perm : sort.Perm raw := List.mergeSort_perm raw le
  have nd (xs : List ι) (ok : xs.Nodup) :
      ((xs.filterMap (fun i => eventPair i (ans i).expires)).map Prod.snd).Nodup := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      obtain ⟨outside,tail⟩ := List.nodup_cons.mp ok
      cases ev : (ans i).expires with
      | top => simpa [eventPair,ev] using ih tail
      | coe e =>
        simp only [List.filterMap_cons,ev,eventPair,List.map_cons,List.nodup_cons]
        refine ⟨?_,ih tail⟩
        intro hh
        obtain ⟨⟨u,j⟩,hpair,hj⟩ := List.mem_map.mp hh
        obtain ⟨v,hv,he⟩ := List.mem_filterMap.mp hpair
        exact outside (((eventPair_some ..).1 he).1.trans hj ▸ hv)
  refine ⟨ans,sort,?_,(perm.map Prod.snd).nodup_iff.mpr (nd _ Finset.univ.nodup_toList),?_⟩
  · simpa [sort,le] using List.pairwise_mergeSort (le := le)
      (fun a b c ab bc => by simpa [le] using (le_trans (by simpa [le] using ab : a.1 ≤ b.1) (by simpa [le] using bc : b.1 ≤ c.1)))
      (fun a b => by simpa [le] using le_total a.1 b.1) raw
  · intro i e; rw [perm.mem_iff,List.mem_filterMap]
    simp [eventPair_some]

end DCH.Kinetic
