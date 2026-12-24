module

public import DCH.Merger.Machine.BridgeSeedCover

/-! Discharge the saved-arc and removed-bridge exceptions for the
native replacement searches. Only the constant-size boundary allowance,
the fresh packet, and genuine unit releases of old phase credit remain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable Overlay
open scoped Classical

private theorem owner_unique {I : Inputs} (dis : exclusive I) {g h : Bool} {q : Point}
    (x : q∈I.side g) (y : q∈I.side h) : g=h := by
  cases g <;> cases h
  · rfl
  · exact (Finset.disjoint_left.mp dis (List.mem_toFinset.mpr x) (List.mem_toFinset.mpr y)).elim
  · exact (Finset.disjoint_left.mp dis (List.mem_toFinset.mpr y) (List.mem_toFinset.mpr x)).elim
  · rfl

variable {I : Inputs} {d : Bool} {v : SpliceView} {fresh pre post : List Point}
local notation "J" => I.replace d v.old fresh
local notation "Side" g => List.toFinset (Inputs.side J g)
local notation "V" => List.toFinset (I.side d)
local notation "S" => List.toFinset (I.side (!d))
local notation "T" => List.toFinset (Inputs.side J d)

private theorem left_pair_charge {g a b L R e} (origin : Origin e (Side g) (Side (!g)) a b (savedLookups (Side g) (Side (!g)) a b L R))
    (legal : LegalReplace I d v.old fresh) {k : Point×Point} (model : PairModel I J d g k) (pair : k∈savedPairs L)
    (sep : GeometricallySeparated (savedPairs L)) (ev : BridgeEvent (Side g) (Side (!g)) e.finish.1 e.finish.2 a b)
    (edge : Adjacent (upperVertices (J).points) e.finish.1 e.finish.2) (ls : e.finish.1∈Side g) (rt : e.finish.2∈Side (!g))
    (old new_ : Finset Point) (csp : ℕ) {i} (moved : (false,i)∈e.result.departures) (inside : IncidentSeed.strict k (e.A.node i).point) :
    departureCredit I J g old new_ csp (e.A.node i).point := by
  have slot : Adjacent (upperVertices ((Side g)∪(Side (!g)) : Finset Point)) e.finish.1 e.finish.2 := side_union J g ▸ edge
  by_cases eq : g=d
  · have arc : EditedArc (Side g) (Side (!g)) k.1 k.2 := by simpa only [PairModel,eq,ite_true] using model
    exact (origin.left_edited_skipped arc pair sep ev slot ls rt moved inside).elim
  · obtain ⟨arc⟩ : Nonempty (SurvivingArc (Side g) (I.side (!g)).toFinset k.1 k.2) := by simpa only [PairModel,eq,ite_false] using model
    have flip : g=(!d) := by cases g <;> cases d <;> simp_all
    have shrink : upperClosure (Side (!g))⊆upperClosure (I.side (!g)).toFinset := by simpa only [flip,Bool.not_not] using legal.shrinking
    have pay := origin.left_surviving_charge arc shrink old new_ csp pair sep ev slot ls rt moved inside
    unfold departureCredit
    have fixed : (J).side g=I.side g := flip ▸ fixedSide I d v.old fresh
    simpa only [fixed] using pay.le

private theorem right_pair_charge {g a b L R e} (origin : Origin e (Side (!g)) (Side g) a b (savedLookups (Side (!g)) (Side g) a b L R))
    (legal : LegalReplace I d v.old fresh) {k : Point×Point} (model : PairModel I J d g k) (pair : k∈savedPairs R)
    (sep : GeometricallySeparated (savedPairs R)) (ev : BridgeEvent (Side (!g)) (Side g) e.finish.1 e.finish.2 a b)
    (edge : Adjacent (upperVertices (J).points) e.finish.1 e.finish.2) (ls : e.finish.1∈Side (!g)) (rt : e.finish.2∈Side g)
    (old new_ : Finset Point) (csp : ℕ) {i} (moved : (true,i)∈e.result.departures) (inside : IncidentSeed.strict k (e.B.node i).point) :
    departureCredit I J g old new_ csp (e.B.node i).point := by
  have slot : Adjacent (upperVertices ((Side (!g))∪(Side g) : Finset Point)) e.finish.1 e.finish.2 := by rw [Finset.union_comm,side_union];exact edge
  by_cases eq : g=d
  · have arc : EditedArc (Side g) (Side (!g)) k.1 k.2 := by simpa only [PairModel,eq,ite_true] using model
    exact (origin.right_edited_skipped arc pair sep ev slot ls rt moved inside).elim
  · obtain ⟨arc⟩ : Nonempty (SurvivingArc (Side g) (I.side (!g)).toFinset k.1 k.2) := by simpa only [PairModel,eq,ite_false] using model
    have flip : g=(!d) := by cases g <;> cases d <;> simp_all
    have shrink : upperClosure (Side (!g))⊆upperClosure (I.side (!g)).toFinset := by simpa only [flip,Bool.not_not] using legal.shrinking
    have pay := origin.right_surviving_charge arc shrink old new_ csp pair sep ev slot ls rt moved inside
    unfold departureCredit
    have fixed : (J).side g=I.side g := flip ▸ fixedSide I d v.old fresh
    simpa only [fixed] using pay.le

theorem Origin.general_departures (ok : I.Legal) (legal : LegalReplace I d v.old fresh) (h : v.Valid V T)
    (gone : v.old∉(J).points) (cut : I.visible=pre++v.old::post) (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (J).points)
    (dis : exclusive I) (newDis : exclusive J) (P : SeedPacket V S v.old) (bank : Bool→List Saved)
    (keys : ∀ g,savedPairs (bank g)=P.pairs v d g) (sep : ∀ g,GeometricallySeparated (savedPairs (bank g)))
    (rev : Bool) (old new_ : Finset Point) (csp : ℕ) {a b e} (origin : Origin e (Side rev) (Side (!rev)) a b
      (savedLookups (Side rev) (Side (!rev)) a b (bank rev) (bank (!rev))))
    (ev : BridgeEvent (Side rev) (Side (!rev)) e.finish.1 e.finish.2 a b)
    (edge : Adjacent (upperVertices (J).points) e.finish.1 e.finish.2) (target : e.finish.2∈editedEnds I J post)
    (ls : e.finish.1∈Side rev) (rt : e.finish.2∈Side (!rev)) {q} (moved : q∈e.departed) :
    q∈fresh ∨ q∈P.corners v ∨ ∃ g,departureCredit I J g old new_ csp q := by
  by_cases born : q∈fresh
  · exact .inl born
  apply Or.inr
  have charge (g : Bool) (present : q∈(J).side g) (k : Point×Point) (key : k∈P.pairs v d g)
      (inside : IncidentSeed.strict k q) : ∃ g,departureCredit I J g old new_ csp q := by
    have model := P.model h legal newDis g key
    have rec_ : k∈savedPairs (bank g) := keys g ▸ key
    obtain ⟨⟨axis,i⟩,walk,rfl⟩ := List.mem_map.mp moved
    cases axis
    · have loc := origin.left_position walk
      obtain rfl := owner_unique newDis present (List.mem_toFinset.mp (upperVertices_subset _ loc.1))
      exact ⟨_,left_pair_charge origin legal model rec_ (sep _) ev edge ls rt old new_ csp walk inside⟩
    · have loc := origin.right_position walk
      have side := owner_unique newDis present (List.mem_toFinset.mp (upperVertices_subset _ loc.1))
      have opp : (!g)=rev := by rw [side,Bool.not_not]
      have charge_ := right_pair_charge (g:=g) (a:=a) (b:=b) (L:=bank rev) (R:=bank g) (e:=e)
        (by simpa only [opp,side,Bool.not_not] using origin) legal model rec_ (sep g)
        (by simpa only [opp,side,Bool.not_not] using ev) edge (opp.symm ▸ ls) (side.symm ▸ rt) old new_ csp walk inside
      exact ⟨g,charge_⟩
  have located := origin.replacement_departures ok legal gone cut oldGP dis rev old new_ csp ev edge target
    (List.mem_toFinset.mp ls) (List.mem_toFinset.mp rt) rfl moved
  obtain ⟨g,present,why⟩ := located.resolve_left born
  rcases why with paid|bad|saved
  · exact .inr ⟨g,paid⟩
  · have prior : q∈I.side g := by cases d <;> cases g <;> first | exact present | exact (splice_mem_source v.old fresh _ present).resolve_right born
    have own := mem_upperChain.mp (ok.side_canonical g ▸ prior)
    exact (P.old_damage h (List.mem_toFinset.mpr legal.present) own bad).imp_right (fun ⟨k,mem,i⟩ => charge g present k mem i)
  · have same : (if g=rev then savedPairs (bank rev) else savedPairs (bank (!rev)))=savedPairs (bank g) := by
      cases g <;> cases rev <;> rfl
    rw [same,keys] at saved
    have input : q∈(J).points := side_union J g ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr present)
    exact (P.saved_cover h legal newDis newGP input saved).imp_right (fun ⟨k,mem,i⟩ => charge g present k mem i)

end DCH.Merger.Physical.BridgeCode
