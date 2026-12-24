module

public import DCH.Splitter.ProbeDynamicSpecial
import Mathlib.Tactic

/-! One bounded record per tree node and one per tier, including both short digits. The extreme payload addresses live in the node. Retained searches need one descriptor in addition to this space. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

def nodes : {h : ℕ} → Tower α h → ℕ
  | _,.empty => 0
  | h,.single _ => 2*2^h-1
  | h,.tier l r m => (2*2^h-1)*(l.rows.length+r.rows.length)+1+nodes m

theorem room (t : Tower α h) :
    nodes t≤2*2^h*(view false t).length ∧ bank t≤(view false t).length := by
  induction t with
  | empty => simp [nodes,view,bank]
  | single => simp [nodes,view,bank]
  | @tier h l r m ih =>
    have len : (view false (.tier l r m)).length=_ := tier_length false l r m
    rw [len,nodes,bank,Nat.sub_mul,Nat.one_mul]
    obtain ⟨cells,coin⟩ := ih
    have ordered : 2*2^h*(l.rows.length+2*(view false m).length+r.rows.length)=
        2*2^h*(l.rows.length+r.rows.length)+2*2^(h+1)*(view false m).length := by
      rw [pow_succ]
      ring
    rw [ordered]
    have := l.small.1
    have := r.small.1
    have := unit_le l
    have := unit_le r
    have enough : l.rows.length+r.rows.length≤2*2^h*(l.rows.length+r.rows.length) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

theorem space (t : Tower α 0) :
    nodes t≤2*(items t).length ∧ bank t≤(items t).length := by
  simpa only [items,List.length_map,pow_zero,Nat.mul_one] using room t

theorem joined_space (z : Joined α) :
    nodes z.left+z.fresh.length+nodes z.right≤2*z.rows.length ∧ z.saved≤92*z.rows.length := by
  obtain ⟨l,b⟩ := space z.left
  obtain ⟨r,c⟩ := space z.right
  rw [Joined.rows,List.length_append,List.length_append,Joined.saved]
  omega

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
