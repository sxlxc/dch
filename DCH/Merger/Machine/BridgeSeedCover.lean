module

public import DCH.Merger.Machine.BridgeSeedPacket

/-! Relate the two measured sets of saved pairs to owner-specific phase
charges. The finite boundary allowance consists solely of old inciding
sources, targets and splice neighbors. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable Overlay
open scoped Classical

theorem fixedSide (I : Inputs) (d : Bool) (p : Point) (fresh : List Point) :
    (I.replace d p fresh).side (!d)=I.side (!d) := by cases d <;> rfl

def PairModel (I J : Inputs) (d g : Bool) (k : Point×Point) :=
  if g=d then EditedArc (J.side g).toFinset (J.side (!g)).toFinset k.1 k.2 else
    Nonempty (SurvivingArc (J.side g).toFinset (I.side (!g)).toFinset k.1 k.2)

theorem IncidentSeed.strict.different {k : Point×Point} {q : Point} (h : strict k q) : k.1≠k.2 := by
  intro eq;simp only [strict,eq,min_self,max_self,Ioo_self,mem_empty_iff_false] at h

namespace SeedPacket
def pairs {V S p} (P : SeedPacket V S p) (v : SpliceView) (d g : Bool) := (if g=d then P.edited v else P.fixed).filter (fun k => k.1≠k.2)

def corners {V S p} (P : SeedPacket V S p) (v : SpliceView) :=
  P.boundaries v ∪ (P.edited v ∪ P.fixed).biUnion (fun k => {k.1,k.2})

theorem corner_count {V S p} (P : SeedPacket V S p) (v : SpliceView) : (P.corners v).card≤16 := by
  let K := P.edited v∪P.fixed
  have cap : (K.biUnion (fun k => {k.1,k.2})).card≤K.card*2 := calc
    _ ≤ ∑ k∈K, ({k.1,k.2} : Finset Point).card := Finset.card_biUnion_le
    _ ≤ ∑ _k∈K, 2 := Finset.sum_le_sum (fun k _ => Finset.card_le_two)
    _ = _ := by simp
  have few : K.card≤4 := P.small v
  change (P.boundaries v ∪ K.biUnion (fun k => {k.1,k.2})).card≤16
  exact (Finset.card_union_le ..).trans (by have := P.boundary_small v;omega)

theorem pairs_sub {V S p} (P : SeedPacket V S p) (v : SpliceView) (d g : Bool) : P.pairs v d g⊆P.edited v∪P.fixed := by
  apply Finset.Subset.trans (Finset.filter_subset _ _)
  split
  · exact Finset.subset_union_left
  · exact Finset.subset_union_right

theorem pair_input {g I J d k} (model : PairModel I J d g k) :
    k.1∈(J.side g).toFinset ∧ k.2∈(J.side g).toFinset := by
  unfold PairModel at model;split at model
  · exact ⟨upperVertices_subset _ model.source,upperVertices_subset _ model.target⟩
  · obtain ⟨arc⟩ := model;exact ⟨upperVertices_subset _ arc.source,arc.target⟩

variable {I : Inputs} {d : Bool} {v : SpliceView} {fresh : List Point}
local notation "J" => I.replace d v.old fresh
local notation "V" => List.toFinset (I.side d)
local notation "S" => List.toFinset (I.side (!d))
local notation "T" => List.toFinset (Inputs.side J d)

theorem model (P : SeedPacket V S v.old) (h : v.Valid V T) (legal : LegalReplace I d v.old fresh) (dis : exclusive J)
    (g : Bool) {k : Point×Point} (key : k∈P.pairs v d g) : PairModel I J d g k := by
  have pv := List.mem_toFinset.mpr legal.present
  have ex : Disjoint T S := by rw [←fixedSide I d v.old fresh];cases d <;> first | exact dis | exact dis.symm
  have raw := (Finset.mem_filter.mp key).1
  by_cases eq : g=d
  · subst g;simp only [ite_true,edited,List.mem_toFinset,List.mem_filterMap] at raw
    obtain ⟨u,_,entry⟩ := raw
    simpa only [PairModel,ite_true,fixedSide] using u.edited_valid h legal.shrinking ex pv entry
  · have flip : g=(!d) := by cases g <;> cases d <;> simp_all
    subst g;simp only [eq,ite_false,fixed,List.mem_toFinset,List.mem_map] at raw
    obtain ⟨u,_,rfl⟩ := raw
    simpa only [PairModel,eq,ite_false,fixedSide,Bool.not_not] using u.fixed_valid pv

theorem old_damage (P : SeedPacket V S v.old) (h : v.Valid V T) (pv : v.old∈V) {g q}
    (own : q∈upperVertices (I.side g).toFinset) (damaged : underRemoved I g v.old q) :
    q∈P.corners v ∨ ∃ k∈P.pairs v d g,IncidentSeed.strict k q := by
  obtain ⟨outside,x,y,old,span,mix,touch⟩ := damaged
  have edge : Adjacent (upperVertices (V∪S : Finset Point)) x y := side_union I d ▸ old
  have bounds (u : IncidentSeed V S v.old) (mem : u∈P.rows) (m : q∈u.boundary v) : q∈P.corners v :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨u,mem,m⟩))
  by_cases eq : g=d
  · subst g
    obtain ⟨u,mem,shape⟩ := P.incident x y edge mix touch
    rcases u.cover_edited h pv own outside (by rw [shape];exact span) with b|⟨k,entry,strict⟩
    · exact .inl (bounds u mem b)
    · refine .inr ⟨k,Finset.mem_filter.mpr ⟨?_,strict.different⟩,strict⟩
      simpa only [ite_true,edited,List.mem_toFinset,List.mem_filterMap] using Exists.intro u (And.intro mem entry)
  · have flip : g=(!d) := by cases g <;> cases d <;> simp_all
    subst g
    rw [Bool.not_not] at mix outside
    have swapped : Mixed V S x y := mix.symm
    obtain ⟨u,mem,shape⟩ := P.incident x y edge swapped touch
    rcases u.cover_fixed pv v own outside (by rw [shape];exact span) with b|strict
    · exact .inl (bounds u mem b)
    · refine .inr ⟨u.fixedPair,Finset.mem_filter.mpr ⟨?_,strict.different⟩,strict⟩
      simp only [eq,ite_false,fixed,List.mem_toFinset];exact List.mem_map_of_mem mem

theorem saved_cover (P : SeedPacket V S v.old) (h : v.Valid V T) (legal : LegalReplace I d v.old fresh) (dis : exclusive J)
    (gp : GeneralPosition (J).points) {g q} (present : q∈(J).points) (saved : onSaved (P.pairs v d g) q) :
    q∈P.corners v ∨ ∃ k∈P.pairs v d g,IncidentSeed.strict k q := by
  obtain ⟨⟨a,b⟩,key,span⟩ := saved
  have both := pair_input (P.model h legal dis g key)
  have mem {w : Point} (m : w∈((J).side g).toFinset) : w∈(J).points := side_union J g ▸ Finset.mem_union_left _ m
  have corner (w : Point) (eq : q=w) (known : w=a ∨ w=b) : q∈P.corners v := Finset.mem_union_right _ <|
    Finset.mem_biUnion.mpr ⟨(a,b),P.pairs_sub v d g key,by simpa only [Finset.mem_insert,Finset.mem_singleton,eq] using known⟩
  by_cases left : q.1=a.1
  · exact .inl (corner a (gp.columns present (mem both.1) left) (.inl rfl))
  by_cases right : q.1=b.1
  · exact .inl (corner b (gp.columns present (mem both.2) right) (.inr rfl))
  refine Or.inr ⟨(a,b),key,?_⟩
  change q.1∈Icc (min a.1 b.1) (max a.1 b.1) at span
  rcases le_total a.1 b.1 with le|le
  · exact ⟨lt_of_le_of_ne span.1 (by simpa [min_eq_left le] using Ne.symm left),lt_of_le_of_ne span.2 (by simpa [max_eq_right le] using right)⟩
  · exact ⟨lt_of_le_of_ne span.1 (by simpa [min_eq_right le] using Ne.symm right),lt_of_le_of_ne span.2 (by simpa [max_eq_left le] using left)⟩

end SeedPacket
end DCH.Merger.Physical.BridgeCode
