module

public import DCH.IntervalTree.Barriers
import Mathlib.Tactic

/-! Forced moves of lines that were already on the envelope just before
a deletion. Their old activity intervals survive whenever both incident
neighbors survive, so at most two such lines can require moving. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Merger Envelope Finset
open scoped Classical

theorem vertex_links {S : Finset Point} {p : Point} {A B : List Point}
    (cut : UpperChain S = A++p::B) : (links A p B).Valid S := by
  have he : (↑(vertexFinset S) : Set Point) = upperVertices S := by ext; simp
  have hv : upperVertices (vertexFinset S) = upperVertices S := by
    unfold upperVertices; rw [he,upperClosure_upperVertices]
  have chain : BaseChain (vertexFinset S) (UpperChain S) :=
    ⟨upperChain_increasing _,fun _ => hv ▸ mem_upperChain,fun _ => by simp⟩
  have valid := links_valid (cut ▸ chain)
  refine ⟨hv ▸ valid.vertex,?_,?_⟩
  · have test := valid.prev_ok
    cases e : (links A p B).prev <;> simp only [e] at test ⊢ <;> rwa [hv] at test
  · have test := valid.next_ok
    cases e : (links A p B).next <;> simp only [e] at test ⊢ <;> rwa [hv] at test

/-- A previously visible survivor whose actual node becomes inadequate
was adjacent to the externally deleted line in the pre-deletion chain. -/
theorem surviving_move_adjacent {S : Finset Point} {p q : Point} {span : Set ℝ}
    (old : q ∈ UpperChain S) (fits : activity S q ⊆ span)
    (forced : ¬ activity (S.erase p) q ⊆ span) :
    (q,p) ∈ pairs (UpperChain S) := by
  obtain ⟨A,B,cut⟩ := List.append_of_mem old
  have ok := vertex_links cut
  obtain ⟨w,hw,miss⟩ := lost_witness (links A q B) ok (T := S.erase p) fits forced
  have member := (witness_activity _ ok).1 hw
  have eq : w = p := by_contra (fun hn => miss (mem_erase.mpr ⟨hn,member⟩))
  subst w
  have nd := (upperChain_increasing S).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [cut] at nd ⊢
  exact (pairs_witness nd).mpr hw

/-- The complete set of such old visible lines has size at most two.
Includes an unbounded end arc and any repeated horizontal coordinates. -/
theorem visible_move_count (S : Finset Point) (p : Point) (span : Point → Set ℝ)
    (fits : ∀ q ∈ vertexFinset S, activity S q ⊆ span q) :
    ((vertexFinset S).filter (fun q => q ≠ p ∧ ¬ activity (S.erase p) q ⊆ span q)).card ≤ 2 := by
  let near := ((pairs (UpperChain S)).filter (fun a => decide (a.2 = p))).map Prod.fst
  have sub : (vertexFinset S).filter (fun q => q ≠ p ∧ ¬ activity (S.erase p) q ⊆ span q) ⊆ near.toFinset := by
    intro q hq
    obtain ⟨hv,_,bad⟩ := mem_filter.mp hq
    have pair := surviving_move_adjacent (mem_upperChain.mpr (mem_vertexFinset.mp hv)) (fits _ hv) bad
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(q,p),List.mem_filter.mpr ⟨pair,by simp⟩,rfl⟩)
  have nd := (upperChain_increasing S).imp (fun h e => h.ne (congrArg Prod.fst e))
  apply (card_le_card sub).trans ((List.toFinset_card_le _).trans ?_)
  simpa [near] using promotion_load _ nd p

end DCH.IntervalTree
