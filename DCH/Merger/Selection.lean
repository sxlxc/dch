module

public import DCH.Merger.Maximal
import Mathlib.Tactic

/-! # Greedy initialization of maximal selected point certificates

The geometric candidates occur in strict origin order. For a candidate after
a selected point, comparing its left exit with the selected right exit decides
whether both closed extents fit. Each candidate is visited once.
-/

@[expose] public section
noncomputable section
namespace DCH.PointCertificate
open Set
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H

theorem interval_congr {a b : C} (eq : a.origin = b.origin) : a.interval = b.interval := by
  have dir := a.rays.directions_congr b.rays eq
  have left (t : ℝ) : a.rays.leftPoint t = b.rays.leftPoint t := by
    simp [VertexRays.leftPoint,dir.1,eq]
  have right (t : ℝ) : a.rays.rightPoint t = b.rays.rightPoint t := by
    simp [VertexRays.rightPoint,dir.2,eq]
  obtain ⟨u,_,v,_,_,hu,_,hv⟩ := b.rays.exits b.inside
  have al := a.leftExit
  have ar := a.rightExit
  rw [left] at al
  rw [right] at ar
  have eqL := ((hu _ a.leftPos.le).mp al).trans ((hu _ b.leftPos.le).mp b.leftExit).symm
  have eqR := ((hv _ a.rightPos.le).mp ar).trans ((hv _ b.rightPos.le).mp b.rightExit).symm
  simp [interval,PointCertificate.left,PointCertificate.right,left,right,eqL,eqR]

/-- A geometric enumeration for the existence proof. Realizing the ray-exit
calculation on the linked outer chain is a separate operation. -/
def candidate (p : Point) : Option C :=
  if h : ∃ c : C, c.origin = p then some h.choose else none

private theorem candidate_origin {p : Point} {c : C} (h : candidate p = some c) : c.origin = p := by
  unfold candidate at h
  split at h
  · rename_i hex
    obtain rfl := Option.some.inj h
    exact hex.choose_spec
  · contradiction

def candidates (S T : Finset Point) (H : Finset Shortcut) : List (PointCertificate S T H) :=
  (UpperChain S).filterMap candidate

theorem candidates_sorted : (candidates S T H).Pairwise (fun p q => p.origin.1 < q.origin.1) := by
  apply List.pairwise_filterMap.mpr ((upperChain_increasing S).imp ?_)
  intro a b hab c hc d hd
  rwa [candidate_origin hc,candidate_origin hd]

private theorem candidates_cover (c : C) : ∃ d ∈ candidates S T H, c.interval = d.interval := by
  have hex : ∃ d : C, d.origin = c.origin := ⟨_,rfl⟩
  refine ⟨hex.choose,List.mem_filterMap.mpr ⟨c.origin,mem_upperChain.mpr c.rays.vertex,?_⟩,
    interval_congr hex.choose_spec.symm⟩
  simp [candidate,hex]

/-- Stream the additional selections following the most recent accepted
certificate. The second component records exactly the number of comparisons. -/
def following (p : C) : List C → List C × ℕ
  | [] => ([],0)
  | c::L => if p.right.1 < c.left.1 then
      let (Q,k) := following c L
      (c::Q,k+1)
    else
      let (Q,k) := following p L
      (Q,k+1)

private theorem following_sublist (p : C) (L : List C) : (following p L).1.Sublist L := by
  induction L generalizing p with
  | nil => simp [following]
  | cons c L ih =>
    by_cases h : p.right.1 < c.left.1
    · simpa [following,h] using (ih c).cons_cons c
    · simpa [following,h] using (ih p).cons c

private theorem following_spec (p : C) (L : List C)
    (hs : (p::L).Pairwise (fun u v => u.origin.1 < v.origin.1)) :
    let Q := (following p L).1
    (p::Q).Pairwise (fun a b => a.right.1 < b.left.1) ∧
    (∀ c ∈ p::L, ∃ d ∈ p::Q, (c.interval ∩ d.interval).Nonempty) ∧
    (following p L).2 = L.length := by
  induction L generalizing p with
  | nil =>
    simp [following]
    exact ⟨_,p.origin_mem⟩
  | cons c L ih =>
    obtain ⟨hp,rest⟩ := List.pairwise_cons.mp hs
    have hc := hp c (by simp)
    by_cases accept : p.right.1 < c.left.1
    · obtain ⟨ord,covered,num⟩ := ih c rest
      simp only [following,accept,↓reduceIte,List.length_cons,num]
      constructor
      · apply List.pairwise_cons.mpr
        refine ⟨?_,ord⟩
        intro e he
        rcases List.mem_cons.mp he with rfl|he
        · exact accept
        · exact accept.trans_le (c.left_exit_mono e
            ((List.pairwise_cons.mp rest).1 e ((following_sublist c L).mem he)))
      · refine ⟨?_,True.intro⟩
        intro e he
        rcases List.mem_cons.mp he with hEq|he
        · subst e
          exact ⟨_,by simp,_,p.origin_mem,p.origin_mem⟩
        · obtain ⟨d,hd,hd'⟩ := covered e he
          exact ⟨d,List.mem_cons_of_mem _ hd,hd'⟩
    · obtain ⟨ord,covered,num⟩ := ih p (List.pairwise_cons.mpr
        ⟨fun e he => hp e (List.mem_cons_of_mem _ he),(List.pairwise_cons.mp rest).2⟩)
      simp only [following,accept,↓reduceIte,List.length_cons,num]
      refine ⟨ord,?_,True.intro⟩
      intro e he
      rcases List.mem_cons.mp he with rfl|he
      · exact covered _ (by simp)
      rcases List.mem_cons.mp he with hEq|he
      · subst e
        exact ⟨p,by simp,_,⟨le_rfl,c.origin_mem.1.trans c.origin_mem.2⟩,
          ⟨p.left_exit_mono c hc,le_of_not_gt accept⟩⟩
      · exact covered _ (List.mem_cons_of_mem _ he)

def select (L : List C) : List C × ℕ :=
  match L with
  | [] => ([],0)
  | p::rest =>
    let (Q,k) := following p rest
    (p::Q,k)

theorem select_spec (L : List C) (hs : L.Pairwise (fun u v => u.origin.1 < v.origin.1)) :
    let Q := (select L).1
    Q.Pairwise (fun a b => a.right.1 < b.left.1) ∧
    (∀ c ∈ L, ∃ d ∈ Q, (c.interval ∩ d.interval).Nonempty) ∧
    (select L).2 ≤ L.length ∧ Q.Sublist L := by
  cases L with
  | nil => simp [select]
  | cons c L =>
    obtain ⟨hd,hc,hn⟩ := following_spec c L hs
    exact ⟨hd,hc,hn.le.trans (by simp), (following_sublist c L).cons_cons c⟩

private theorem separated_disjoint {L : List C} (hs : L.Pairwise (fun a b => a.right.1 < b.left.1)) :
    (↑L.toFinset : Set C).PairwiseDisjoint interval := by
  induction L with
  | nil => simp
  | cons c L ih =>
    obtain ⟨hc,hr⟩ := List.pairwise_cons.mp hs
    simp only [List.toFinset_cons,Finset.coe_insert,Set.pairwiseDisjoint_insert]
    refine ⟨ih hr,?_⟩
    intro d hd _
    exact Set.disjoint_left.mpr fun _ h₁ h₂ => (hc d (List.mem_toFinset.mp hd)).not_ge (h₂.1.trans h₁.2)

/-- The chosen set is maximal among all geometrically eligible certificates,
including every possible witness at a coincident origin. Comparisons after
candidate-ray construction are bounded by the input chain length. -/
theorem select_maximal (S T : Finset Point) (H : Finset Shortcut) :
    let result := select (candidates S T H)
    Maximal result.1.toFinset ∧ result.2 ≤ (UpperChain S).length := by
  obtain ⟨hs,hc,hk,_⟩ := select_spec _ (candidates_sorted (S := S) (T := T) (H := H))
  refine ⟨⟨separated_disjoint hs,?_⟩,hk.trans (List.length_filterMap_le ..)⟩
  intro c
  obtain ⟨d,hd,he⟩ := candidates_cover c
  obtain ⟨e,hm,h⟩ := hc _ hd
  exact ⟨e,List.mem_toFinset.mpr hm,he ▸ h⟩

end DCH.PointCertificate
