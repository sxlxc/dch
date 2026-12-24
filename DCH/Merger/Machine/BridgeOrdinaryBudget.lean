module

public import DCH.Merger.Machine.BridgeCreditLedger

/-! Output-sensitive settlement of the native searches for a replacement
whose old public neighbors belong to the edited source. No old mixed
bridge is removed in this case, and the bypass directories are empty. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable Overlay
open scoped Classical

theorem next_of_edge {I : Inputs} {pre post pivot y} (cut : I.visible=pre++pivot::post)
    (edge : Adjacent (upperVertices I.points) pivot y) : post.head?=some y := by
  cases post with
  | nil =>
    have old := upperChain_increasing I.points
    change I.visible.Pairwise _ at old
    rw [cut,List.pairwise_append] at old
    have hy := mem_upperChain.mpr edge.2.1
    change y∈I.visible at hy
    rw [cut,List.mem_append] at hy
    rcases hy with lo|same
    · exact (edge.2.2.1.asymm (old.2.2 y lo pivot List.mem_cons_self)).elim
    · have eq : y=pivot := by simpa using same
      exact (edge.2.2.1.ne (congrArg Prod.fst eq.symm)).elim
  | cons x xs =>
    have split : I.visible=(pre++[pivot])++x::xs := by simpa using cut
    have other : Adjacent (upperVertices I.points) pivot x := (prev_iff split).mp (by simp)
    have eq : x=y := upperVertex_x_injective other.2.1 edge.2.1 <|
      le_antisymm (other.2.2.2 y edge.2.1 edge.2.2.1) (edge.2.2.2 x other.2.1 other.2.2.1)
    simp [eq]

private theorem no_mixed {I : Inputs} {a b : Point} {d : Bool} (x : a∈I.side d) (y : b∈I.side d) (g : Bool) :
    ¬Mixed (I.side g).toFinset (I.side (!g)).toFinset a b := by
  cases d <;> cases g <;> simp_all [Inputs.side,Mixed]

variable {I : Inputs} {d : Bool} {pivot : Point} {fresh pre post : List Point}
local notation "J" => I.replace d pivot fresh

theorem no_removed_bridge (legal : LegalReplace I d pivot fresh) (cut : I.visible=pre++pivot::post)
    (left : ∀ x,pre.getLast?=some x → x∈I.side d) (right : ∀ x,post.head?=some x → x∈I.side d)
    (g : Bool) (q : Point) : ¬underRemoved I g pivot q := by
  rintro ⟨_,x,y,edge,_,mixed,eq|eq⟩
  · subst x;exact no_mixed legal.present (right y (next_of_edge cut edge)) g mixed
  · subst y;exact no_mixed (left x ((prev_iff cut).mpr edge)) legal.present g mixed

private theorem empty_lookups (S T : Finset Point) (a b : Point) (g : Bool) (i : ℕ) (f : Bool) :
    savedLookups S T a b [] [] g i f=none := by
  cases g <;> simp [savedLookups,savedPairs,restrictPairs,lookup]

theorem Origin.uses_empty {S T : Finset Point} {a b : Point} {e : ExecutedSearch}
    (origin : Origin e S T a b (savedLookups S T a b [] [])) : e.UsesTable ∅ := by
  obtain ⟨plan,rfl⟩ := origin.plan
  intro g i f k eq
  change savedLookups S T a b [] [] g i f=some k at eq
  rw [empty_lookups] at eq
  contradiction

/-- The native work and the full next bridge potential are paid by the
old potential and a linear deposit for the inserted packet. The only
conditions on the executions are their geometry, their actual starting
tables, and membership in the public request filter. -/
theorem same_owner_budget (ok : I.Legal) (legal : LegalReplace I d pivot fresh)
    (gone : pivot∉(J).points) (cut : I.visible=pre++pivot::post)
    (left : ∀ x,pre.getLast?=some x → x∈I.side d) (right : ∀ x,post.head?=some x → x∈I.side d)
    (oldGP : GeneralPosition I.points) (newGP : GeneralPosition (J).points) (dis : exclusive I) (newDis : exclusive J)
    (oldSel newSel : Finset Point) (persist : PreservesSelections I J oldSel newSel) (csp : ℕ)
    (Z : Finset Tagged) (scheduled : Z⊆requests I J pivot) (run : Tagged→ExecutedSearch)
    (assigned : ∀ z∈Z, Assigned J z (run z).finish) (active : ∀ z∈Z,activeTag pre.getLast? post.head? z)
    (start : ∀ z∈Z, ∃ rev a b, let S := ((J).side rev).toFinset; let T := ((J).side (!rev)).toFinset
      Origin (run z) S T a b (savedLookups S T a b [] []) ∧
      BridgeEvent S T (run z).finish.1 (run z).finish.2 a b ∧ (run z).finish.1∈S ∧ (run z).finish.2∈T) :
    let k := 18*(iteration.cost+2)
    (∑ z∈Z,searchCost (run z).departed.length)+bridgePotential J newSel csp*k ≤
      (2*fresh.length+20)*searchCost 0+(bridgePotential I oldSel csp+fresh.length*(csp+4))*k := by
  let D := Z.biUnion (fun z => (run z).departed.toFinset)
  have tables (z) (hz : z∈Z) : (run z).UsesTable ∅ := by
    obtain ⟨_,_,_,origin,_⟩ := start z hz
    exact origin.uses_empty
  have native := replacement_search_budget ok legal oldGP newGP dis newDis Z scheduled run assigned tables (by simp)
  have movement (q) (m : q∈D) : q∈fresh ∨ ∃ g, departureCredit I J g oldSel newSel csp q := by
    obtain ⟨z,hz,mq⟩ := Finset.mem_biUnion.mp m
    obtain ⟨rev,a,b,origin,event,ls,rt⟩ := start z hz
    have target := (activeTag_iff legal gone cut (assigned z hz)).mp (active z hz)
    have where_ := origin.replacement_departures ok legal gone cut oldGP dis rev oldSel newSel csp event
      (assigned z hz).1 target (List.mem_toFinset.mp ls) (List.mem_toFinset.mp rt) rfl (List.mem_toFinset.mp mq)
    rcases where_ with born|⟨g,_,paid|damaged|arc⟩
    · exact .inl born
    · exact .inr ⟨g,paid⟩
    · exact (no_removed_bridge legal cut left right g q damaged).elim
    · simp [onSaved,savedPairs] at arc
  have settle := settle_departures legal newDis persist csp D movement
  let k := 18*(iteration.cost+2)
  have time : (∑ z∈Z,searchCost (run z).departed.length) ≤ (2*fresh.length+20)*searchCost 0+D.card*k := by
    simpa only [D,k,Nat.mul_assoc] using native
  dsimp only
  calc
    _ ≤ (2*fresh.length+20)*searchCost 0+D.card*k+bridgePotential J newSel csp*k := Nat.add_le_add_right time _
    _ = (2*fresh.length+20)*searchCost 0+(bridgePotential J newSel csp+D.card)*k := by ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right k settle) _

end DCH.Merger.Physical.BridgeCode
