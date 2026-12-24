module

public import DCH.Kinetic.QueueModel

/-! The index family for a query consists of nonvacant physical records.
All selection and answer fields are recovered by reading a cache slot. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild

abbrev Occupied {h} (c : Cache (Option Record) h) := {r : Route h // (c.get r).isSome}

def ownerSlots {h} (c : Cache (Option Record) h) : Slots (Occupied c) h where
  locate := Subtype.val
  owner r := if hv : (c.get r).isSome then some ⟨r,hv⟩ else none
  names := by
    intro r i
    split
    next hv => simp [Subtype.ext_iff]
    next hn => simp [show r ≠ i.val by rintro rfl; exact hn i.property]

def fromStored {B t} {value : Option Record} (ok : SeekOK B t value) (has : value.isSome) : RightAnswer B t :=
  let v := value.get has
  have he : value = some v := (Option.some_get has).symm
  let witness := (ok.answer v he).choose
  fromRecord v witness (ok.answer v he).choose_spec.symm

theorem fromStored_val {B t} {value : Option Record} (ok : SeekOK B t value) (has : value.isSome) :
    record (fromStored ok has) = value.get has := rfl

def Layer.family {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h)
    (i : Occupied s.secondary.records) := P.lines (s.blocks.get i.val)

def Layer.answers {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (i : Occupied s.secondary.records) : RightAnswer (s.family P i) t := fromStored (ok.answers i.val) i.property

theorem Layer.occupied_mem {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h)
    (ok : s.OK P) (i : Occupied s.secondary.records) : i.val ∈ s.ranks.flatten := by
  by_contra! hn
  have empty := (ok.answers i.val).vacant.2 (by rw [ok.unused i.val hn,P.empty_set])
  have bad := i.property
  simp [empty] at bad

theorem Layer.family_live {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P) :
    Finset.univ.biUnion (s.family P) = s.live P := by
  ext p
  simp only [Finset.mem_biUnion,Finset.mem_univ,true_and,Layer.live,flatten_rank,mem_blockUnion,List.mem_map,Layer.family]
  constructor
  · rintro ⟨i,hm⟩; exact ⟨_,⟨_,s.occupied_mem P ok i,rfl⟩,hm⟩
  · rintro ⟨_,⟨i,_,rfl⟩,hm⟩
    have h : (s.secondary.records.get i).isSome := Option.isSome_iff_ne_none.mpr (fun hh =>
      Finset.notMem_empty p (((ok.answers i).vacant.1 hh) ▸ hm))
    exact ⟨⟨i,h⟩,hm⟩

theorem Layer.family_apart {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P) :
    Pairwise (fun i j => Disjoint (s.family P i) (s.family P j)) := by
  have pair := ok.apart
  unfold Apart at pair
  rw [flatten_rank,List.pairwise_map] at pair
  intro i j ne
  have hi := s.occupied_mem P ok i
  have hj := s.occupied_mem P ok j
  have ne' : i.val ≠ j.val := fun e => ne (Subtype.ext e)
  let L (r : Route h) := P.lines (s.blocks.get r)
  have use (xs : List (Route h)) (hw : xs.Pairwise (fun x y => Disjoint (L x) (L y)))
      (mi : i.val ∈ xs) (mj : j.val ∈ xs) : Disjoint (L i.val) (L j.val) := by
    induction xs with
    | nil => simp at mi
    | cons a xs ih =>
      obtain ⟨atHead,next⟩ := List.pairwise_cons.mp hw
      rcases List.mem_cons.mp mi with ha|ha <;> rcases List.mem_cons.mp mj with hb|hb
      · exact False.elim (ne' (ha.trans hb.symm))
      · exact ha ▸ atHead _ hb
      · exact hb ▸ (atHead _ ha).symm
      · exact ih next ha hb
  exact use _ pair hi hj

theorem Layer.occupied_cap {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P) :
    Fintype.card (Occupied s.secondary.records) ≤ s.ranks.flatten.length := by
  let send (i : Occupied s.secondary.records) : s.ranks.flatten.toFinset :=
    ⟨i.val,List.mem_toFinset.mpr (s.occupied_mem P ok i)⟩
  exact (Fintype.card_le_of_injective send (fun _ _ he => Subtype.ext (congrArg (fun z : s.ranks.flatten.toFinset => z.val) he))).trans
    (by rw [Fintype.card_coe]; exact List.toFinset_card_le _)

end DCH.Kinetic
