module

public import DCH.Merger.PublicEqualityDamage
public import DCH.Merger.EventUnique
import Mathlib.Tactic

/-! Replacement bounds for the tagged records actually issued by the
initialization sweeps, including a finite crossing becoming a side record
at a coordinate that remains an equality. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay EventLinks
open scoped Classical

def Inputs.eventSet (I : Inputs) := (sortedEvents I.left I.right).1.toFinset

def Inputs.sideSet (I : Inputs) := (sideEvents I.left I.right).toFinset

theorem sideSet_card (I : Inputs) : I.sideSet.card ≤ 4 :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le ..)

theorem eventSet_spec {I : Inputs} (ok : I.Legal) (gp : GeneralPosition I.points)
    (dis : Disjoint I.left.toFinset I.right.toFinset) :
    (∀ z, z ∈ I.eventSet ↔ z.Genuine I.left.toFinset I.right.toFinset) ∧
    (∀ z ∈ I.eventSet, z.tag≠.finite → z ∈ I.sideSet) := by
  have spec := (sortedEvents_spec gp dis).2.1
  have tags : ∀ z, z ∈ I.eventSet ↔ z.Genuine I.left.toFinset I.right.toFinset := by
    intro z
    simpa only [Inputs.eventSet,List.mem_toFinset,←ok.1,←ok.2] using spec z
  refine ⟨tags,?_⟩
  intro z hz nt
  rcases (tags z).mp hz with hf | hs
  · exact (nt hf.1).elim
  · apply List.mem_toFinset.mpr
    apply sideEvents_spec.mpr
    simpa only [←ok.1,←ok.2] using hs

private theorem event_delta {I J : Inputs} (hi : I.Legal) (hj : J.Legal)
    (gi : GeneralPosition I.points) (gj : GeneralPosition J.points)
    (di : Disjoint I.left.toFinset I.right.toFinset) (dj : Disjoint J.left.toFinset J.right.toFinset)
    {D : Finset Point} (delta : (D : Set Point)=I.equalities \ J.equalities) :
    (I.eventSet \ J.eventSet).card ≤ D.card+8 := by
  let mk (p : Point) : Tagged := ⟨p,.finite⟩
  let reroute := J.sideSet.image (fun z => mk z.point)
  have si := eventSet_spec hi gi di
  have sj := eventSet_spec hj gj dj
  have sub : I.eventSet \ J.eventSet ⊆ (D.image mk ∪ reroute) ∪ I.sideSet := by
    intro z hz
    obtain ⟨yes,no⟩ := Finset.mem_sdiff.mp hz
    by_cases finite : z.tag=.finite
    · have ez : mk z.point=z := by cases z; simp_all [mk]
      have orig : z.point ∈ I.equalities := (events_cover gi di z.point).mp ⟨z,(si.1 z).mp yes,rfl⟩
      apply Finset.mem_union_left
      by_cases dest : z.point ∈ J.equalities
      · obtain ⟨v,gen,same⟩ := (events_cover gj dj z.point).mpr dest
        have issued := (sj.1 v).mpr gen
        have changed : v.tag≠.finite := by
          intro sameTag
          have eq : v=z := by cases v; cases z; simp_all
          exact no (eq ▸ issued)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,sj.2 _ issued changed,same ▸ ez⟩)
      · have mem : z.point ∈ D := (show z.point ∈ (D : Set Point) by rw [delta]; exact ⟨orig,dest⟩)
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,mem,ez⟩)
    · exact Finset.mem_union_right _ (si.2 z yes finite)
  have a : (D.image mk).card ≤ D.card := Finset.card_image_le
  have b : reroute.card ≤ 4 := Finset.card_image_le.trans (sideSet_card J)
  have c := sideSet_card I
  have n := Finset.card_union_le (D.image mk) reroute
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (by omega))

theorem LegalReplace.tagged_damage {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (valid : I.Legal) (rep : LegalReplace I d p L)
    (before : GeneralPosition I.points) (after : GeneralPosition (I.replace d p L).points)
    (oldDis : Disjoint I.left.toFinset I.right.toFinset)
    (newDis : Disjoint (I.replace d p L).left.toFinset (I.replace d p L).right.toFinset) :
    let J := I.replace d p L
    (I.eventSet \ J.eventSet).card ≤ 12 ∧ (J.eventSet \ I.eventSet).card ≤ 2*L.length+14 := by
  obtain ⟨D,F,del,add,nd,nf⟩ := rep.equality_damage valid before after oldDis newDis
  have first := event_delta valid rep.result before after oldDis newDis del
  have second := event_delta rep.result valid after before newDis oldDis add
  exact ⟨first.trans (by omega),second.trans (by omega)⟩

end DCH.Merger
