module

public import DCH.Merger.BaseUpdate
import Mathlib.Tactic

/-! Producing the ordered difference from the changed base records. -/

@[expose] public section

namespace DCH.Merger

/-- New and previously hidden candidate records in increasing order. The
previous visibility flag can be read from its old union links. -/
structure Candidate where
  neighbors : Neighbors
  previouslyVisible : Bool

/-- Input invariant of the local pass. Only records with modified incident
links must be supplied. At an omitted record both old and new links agree. -/
structure CandidateRun (B B' : Finset Point) (c : Point) (C : List Candidate) : Prop where
  sorted : C.Pairwise (fun u v => u.neighbors.point.1 < v.neighbors.point.1)
  records : ∀ n ∈ C, n.neighbors.Valid B' ∧
    (n.previouslyVisible = true ↔ n.neighbors.point ∈ upperVertices (insert c B : Finset Point))
  outside : ∀ q ∈ B', q ∉ C.map (fun n => n.neighbors.point) →
    ∃ N : Neighbors, N.point = q ∧ N.Valid B ∧ N.Valid B'

/-- A single pass over the affected records. -/
noncomputable def localVisible (c : Point) : List Candidate → List Point × ℕ
  | [] => ([],0)
  | n::rest =>
    let (out,k) := localVisible c rest
    if !n.previouslyVisible && n.neighbors.withSingleton c then
      (n.neighbors.point::out,k+1) else (out,k+1)

private theorem localVisible_mem (c p : Point) (C : List Candidate) :
    p ∈ (localVisible c C).1 ↔ ∃ n ∈ C, n.neighbors.point = p ∧ n.previouslyVisible = false ∧
      n.neighbors.withSingleton c = true := by
  induction C with
  | nil => simp [localVisible]
  | cons n tail ih =>
    simp only [localVisible]
    split <;> simp_all; grind

private theorem localVisible_sublist (c : Point) (C : List Candidate) :
    (localVisible c C).1.Sublist (C.map (fun n => n.neighbors.point)) := by
  induction C with
  | nil => exact .slnil
  | cons n tail ih =>
    simp only [localVisible,List.map_cons]
    split
    · exact ih.cons_cons _
    · exact ih.cons _

theorem localVisible_cost (c : Point) (C : List Candidate) : (localVisible c C).2 = C.length := by
  induction C with
  | nil => rfl
  | cons n tail ih => simp only [localVisible]; split <;> simp [ih]

/-- Compose the classified base records with the singleton if its checked
visibility changed from hidden to exposed. -/
noncomputable def baseReport (c : Point) (was isNow : Bool) (C : List Candidate) :
    List Point × ℕ :=
  let (visible,k) := localVisible c C
  let (out,m) := mergeStreams visible (if !was && isNow then [c] else [])
  (out,k+m+1)

theorem baseReport_correct {B B' : Finset Point} {c : Point} (hB : c ∉ B) (hB' : c ∉ B')
    {C : List Candidate} (rep : CandidateRun B B' c C) {was isNow : Bool}
    (hwas : was = true ↔ c ∈ upperVertices (insert c B : Finset Point))
    (hnow : isNow = true ↔ c ∈ upperVertices (insert c B' : Finset Point)) :
    let r := baseReport c was isNow C
    r.1 = (UpperChain (insert c B')).filter (fun p => decide (p ∉ UpperChain (insert c B))) ∧
    r.2 ≤ 2*C.length + 2 := by
  let V := (localVisible c C).1
  let X : List Point := if !was && isNow then [c] else []
  have hv (p : Point) : p ∈ V ↔ p ∈ B' ∧ p ∈ upperVertices (insert c B' : Finset Point)
      ∧ p ∉ upperVertices (insert c B : Finset Point) := by
    rw [show V = _ from rfl,localVisible_mem]
    constructor
    · rintro ⟨n,hn,rfl,h₁,h₂⟩
      have ⟨hn',hvis⟩ := rep.records _ hn
      exact ⟨upperVertices_subset _ hn'.vertex, (hn'.withSingleton_correct c hB').mp h₂,
        fun he => Bool.noConfusion (h₁.symm.trans (hvis.mpr he))⟩
    · rintro ⟨hp,hv,hn⟩
      by_cases mem : p ∈ C.map (fun n => n.neighbors.point)
      · obtain ⟨n,hnC,rfl⟩ := List.mem_map.mp mem
        obtain ⟨hN,hprev⟩ := rep.records _ hnC
        refine ⟨n,hnC,rfl,?_,(hN.withSingleton_correct c hB').mpr hv⟩
        cases hf : n.previouslyVisible
        · rfl
        · exact (hn (hprev.mp hf)).elim
      · obtain ⟨n,rfl,hN,hN'⟩ := rep.outside p hp mem
        exact (hn ((singleton_visibility_local hN hN' hB hB').mpr hv)).elim
  have hx (p : Point) : p ∈ X ↔ p = c ∧ c ∈ upperVertices (insert c B' : Finset Point) ∧
      c ∉ upperVertices (insert c B : Finset Point) := by
    cases was <;> cases isNow <;> simp_all [X]
  have hsub := localVisible_sublist c C
  have sortedC : (C.map (fun n => n.neighbors.point)).Pairwise (fun p q => p.1 < q.1) :=
    List.pairwise_map.mpr rep.sorted
  have sortedV := sortedC.sublist hsub
  have sortedX : X.Pairwise (fun p q => p.1 < q.1) := by dsimp [X]; split <;> simp
  have hm := mergeStreams_spec_public V X
  obtain ⟨hperm,hweak,hcost⟩ := hm (sortedV.imp (fun h => h.le)) (sortedX.imp (fun h => h.le))
  let R := (mergeStreams V X).1
  have hmem (p : Point) : p ∈ R ↔ p ∈ upperVertices (insert c B' : Finset Point) ∧
      p ∉ upperVertices (insert c B : Finset Point) := by
    rw [hperm.mem_iff,List.mem_append,hv,hx]
    constructor
    · rintro (⟨_,hp,hn⟩ | ⟨rfl,hp,hn⟩) <;> exact ⟨hp,hn⟩
    · rintro ⟨hp,hn⟩
      rcases Finset.mem_insert.mp (upperVertices_subset _ hp) with rfl | hB
      · exact .inr ⟨rfl,hp,hn⟩
      · exact .inl ⟨hB,hp,hn⟩
  have nd {K : List Point} (s : K.Pairwise (fun p q => p.1 < q.1)) : K.Nodup :=
    s.imp (fun hxy he => (he ▸ hxy).false)
  have hd : R.Nodup := hperm.nodup_iff.mpr (List.nodup_append.mpr
    ⟨nd sortedV,nd sortedX,by rintro x hV _ hX rfl; exact hB' (((hx x).mp hX).1 ▸ ((hv x).mp hV).1)⟩)
  have hs := (upperChain_increasing (insert c B')).filter
    (fun p => decide (p ∉ UpperChain (insert c B)))
  have outPerm := (List.perm_ext_iff_of_nodup hd (nd hs)).mpr (fun x => by
    rw [hmem]; simp only [List.mem_filter,mem_upperChain,decide_eq_true_eq])
  have hEq := outPerm.eq_of_pairwise (le := fun p q => p.1 ≤ q.1)
    (fun x y hx hy h₁ h₂ => upperVertex_x_injective ((hmem x).mp hx).1
      ((hmem y).mp (outPerm.mem_iff.mpr hy)).1 (h₁.antisymm h₂)) hweak (hs.imp (fun h => h.le))
  refine ⟨hEq,?_⟩
  have hlV := hsub.length_le
  have hlX : X.length ≤ 1 := by dsimp [X]; split <;> simp
  simp only [List.length_map] at hlV
  change (localVisible c C).2 + (mergeStreams V X).2 + 1 ≤ _
  rw [localVisible_cost]
  change V.length ≤ C.length at hlV
  omega

end DCH.Merger
