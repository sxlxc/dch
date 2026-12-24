module

public import DCH.IntervalTree.VisibleMoves
public import DCH.IntervalTree.Packing
public import DCH.Kinetic.Neighbor
import Mathlib.Tactic

/-! Geometric chunk endpoints from the actual ordered upper chain. Primal
order is reversed in the dual envelope. Consecutive closed activity
intervals meet at the slope of the common primal edge. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Merger Envelope

def lowerEnd (p : Point) : Option Point → EReal
  | none => ⊥
  | some q => ↑(edgeSlope p q)

def upperEnd (p : Point) : Option Point → EReal
  | none => ⊤
  | some q => ↑(edgeSlope q p)

theorem line_endpoints {S : Finset Point} (pre : List Point) (p : Point) (post : List Point)
    (eq : UpperChain S = pre ++ p::post) (x : ℝ) :
    x ∈ activity S p ↔ lowerEnd p post.head? ≤ x ∧ (x : EReal) ≤ upperEnd p pre.getLast? := by
  let n := links pre p post
  have valid := vertex_links eq
  have cert := (witness_activity n valid).2.2
  change activity (witnesses n) p = activity S p at cert
  rw [←cert]
  have pv := valid.prev_ok
  have nx := valid.next_ok
  cases hl : pre.getLast? <;> cases hr : post.head? <;>
    simp only [links,hl,hr] at pv nx <;>
    simp [witnesses,n,links,hl,hr,activity,lowerEnd,upperEnd] <;>
    first | tauto | exact dual_le_left pv.2.2.1 x | exact dual_le_right nx.2.2.1 x |
      simp [dual_le_left pv.2.2.1 x,dual_le_right nx.2.2.1 x,and_comm]

theorem chunk_endpoints {S : Finset Point} (pre : List Point) (first : Point) (rest post : List Point)
    (eq : UpperChain S = pre ++ first::(rest++post)) (x : ℝ) :
    (∃ a ∈ first::rest, x ∈ activity S a) ↔
      lowerEnd ((first::rest).getLastD first) post.head? ≤ x ∧ (x : EReal) ≤ upperEnd first pre.getLast? := by
  induction rest generalizing pre first x with
  | nil => simpa using line_endpoints pre first post eq x
  | cons b bs ih =>
    let k := edgeSlope first b
    have tail : UpperChain S = (pre++[first]) ++ b::(bs++post) := by simpa [List.append_assoc] using eq
    have join := line_endpoints pre first (b::(bs++post)) (by simpa using eq)
    have edge : Adjacent (upperVertices S) first b := (vertex_links (A := pre) (B := b::(bs++post))
      (by simpa using eq)).next_ok
    obtain ⟨la,ra⟩ := Kinetic.activity_edge edge
    have split₁ (t : ℝ) : t ∈ activity S first ↔ (k : EReal) ≤ t ∧ (t : EReal) ≤ upperEnd first pre.getLast? :=
      join t
    have split₂ (t : ℝ) : (∃ a ∈ b::bs, t ∈ activity S a) ↔
        lowerEnd ((b::bs).getLastD b) post.head? ≤ t ∧ (t : EReal) ≤ k := by
      have hh := ih (x := t) (pre++[first]) b tail
      simpa [upperEnd,k] using hh
    have h₁ := ((split₁ k).mp la).2
    have h₂ := ((split₂ k).mp ⟨b,List.mem_cons_self,ra⟩).1
    have last : (first::b::bs).getLastD first = (b::bs).getLastD b := by
      simp [List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)]
    rw [last]
    change (∃ a ∈ first::(b::bs), x ∈ activity S a) ↔ _
    simp only [List.exists_mem_cons_iff,split₁,split₂]
    constructor
    · rintro (⟨lo,hi⟩|⟨lo,hi⟩)
      · exact ⟨h₂.trans lo,hi⟩
      · exact ⟨lo,hi.trans h₁⟩
    · rintro ⟨lo,hi⟩
      exact (le_total (k : EReal) x).elim (fun le => Or.inl ⟨le,hi⟩) (fun le => Or.inr ⟨lo,le⟩)

end DCH.IntervalTree
