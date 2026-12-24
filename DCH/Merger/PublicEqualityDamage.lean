module

public import DCH.Merger.NewEqualities
import Mathlib.Tactic

/-! Bounds for both differences of the actual untagged equality sets
before and after a public replacement. Either side may be edited,
including a legal replacement retaining its designated coordinate. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

private theorem selected_splice (I : Inputs) (d : Bool) (p : Point) (L : List Point) :
    (I.replace d p L).side d=splice p L (I.side d) := by cases d <;> rfl

private theorem mem_inserted_splice {A L : List Point} {p q : Point}
    (present : p ∈ A) (mem : q ∈ L) : q ∈ splice p L A := by
  induction A with
  | nil => simp at present
  | cons a tail ih =>
    by_cases eq : a=p
    · simpa [splice,eq] using (show q ∈ L++tail from List.mem_append_left _ mem)
    · simp only [splice,eq,↓reduceIte]
      exact .tail _ (ih ((List.mem_cons.mp present).resolve_left (Ne.symm eq)))

theorem LegalReplace.side_retained {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (rep : LegalReplace I d p L) (kept : p ∈ L) :
    upperClosure ((I.replace d p L).side d).toFinset=upperClosure (I.side d).toFinset := by
  refine rep.shrinking.antisymm (upperClosure_mono ?_)
  intro q hq
  have prev := List.mem_toFinset.mp hq
  apply List.mem_toFinset.mpr
  rw [selected_splice]
  by_cases eq : q=p
  · subst q
    exact mem_inserted_splice rep.present kept
  · exact mem_splice_of_ne prev eq

def Inputs.equalities (I : Inputs) : Set Point :=
  upperHull I.left.toFinset ∩ upperHull I.right.toFinset

theorem Inputs.equalities_sides (I : Inputs) (d : Bool) :
    I.equalities=upperHull (I.side d).toFinset ∩ upperHull (I.side (!d)).toFinset := by
  cases d
  · rfl
  · exact Set.inter_comm ..

/-- The number of destroyed real equality coordinates is uniformly bounded.
All newly created real coordinates are billed to the replacement list.
Singletons and changes at either unbounded end are included. -/
theorem LegalReplace.equality_damage {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (valid : I.Legal) (rep : LegalReplace I d p L)
    (before : GeneralPosition I.points) (after : GeneralPosition (I.replace d p L).points)
    (oldDis : Disjoint I.left.toFinset I.right.toFinset)
    (newDis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset) :
    let J := I.replace d p L
    ∃ lost fresh : Finset Point, (lost : Set Point)=I.equalities \ J.equalities ∧
      (fresh : Set Point)=J.equalities \ I.equalities ∧ lost.card ≤ 4 ∧ fresh.card ≤ 2*L.length+6 := by
  let J := I.replace d p L
  let S := (I.side (!d)).toFinset
  let T := (I.side d).toFinset
  let U := (J.side d).toFinset
  have fixed_ : J.side (!d)=I.side (!d) := by cases d <;> rfl
  have orig : I.equalities=upperHull T ∩ upperHull S := I.equalities_sides d
  have dest : J.equalities=upperHull U ∩ upperHull S := by rw [J.equalities_sides d,fixed_]
  change ∃ lost fresh : Finset Point, _ ∧ _ ∧ _ ∧ _
  by_cases kept : p ∈ L
  · have eq := congrArg frontier (rep.side_retained kept)
    change upperHull U=upperHull T at eq
    have same : J.equalities=I.equalities := by rw [dest,orig,eq]
    refine ⟨∅,∅,?_,?_,by simp,by simp⟩
    · rw [Finset.coe_empty]
      change (∅ : Set Point)=I.equalities \ J.equalities
      simp [same]
    · rw [Finset.coe_empty]
      change (∅ : Set Point)=J.equalities \ I.equalities
      simp [same]
  obtain ⟨v,h,_,_,_,freshEq⟩ := rep.splice_view valid kept
  have hypotheses (K : Inputs) (g : GeneralPosition K.points) (dis : Disjoint K.left.toFinset K.right.toFinset) :
      GeneralPosition ((K.side d).toFinset ∪ (K.side (!d)).toFinset : Finset Point) ∧
      Disjoint (K.side d).toFinset (K.side (!d)).toFinset := by
    cases d
    · exact ⟨g,dis⟩
    · exact ⟨by simpa [Inputs.side,Inputs.points,Finset.union_comm] using g,dis.symm⟩
  have a := hypotheses I before oldDis
  have b := hypotheses J after newDis
  rw [fixed_] at b
  obtain ⟨D,deleted,nd⟩ := h.lost_equalities_bound rep.shrinking a.1 a.2
  obtain ⟨F,created,nf⟩ := h.new_equalities_bound b.1 b.2
  change (D : Set Point)=(upperHull T ∩ upperHull S) \ upperHull U at deleted
  change (F : Set Point)=(upperHull U ∩ upperHull S) \ upperHull T at created
  refine ⟨D,F,?_,?_,nd,freshEq ▸ nf⟩
  · change (D : Set Point)=I.equalities \ J.equalities
    rw [deleted,orig,dest]
    ext x
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  · change (F : Set Point)=J.equalities \ I.equalities
    rw [created,orig,dest]
    ext x
    simp only [mem_sdiff,mem_inter_iff]
    tauto

end DCH.Merger
