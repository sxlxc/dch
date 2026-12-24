module
public import DCH.Unified.Merger.DisjointCoreCreate.CellClean
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Archive Anchors Bridge
open TieBookWrapper (volume)
namespace Cell

def rate := (MergerReplace.allowance (Origins.rate+(treeRate+432)*56+5000)).val

private theorem calcBound (n a b k g l m p q w r : ℕ) (pos : 1 ≤ n) (src : l ≤ 8*n)
    (count : g ≤ 16*n) (mass_ : m ≤ 56*n) (stage : p ≤ q+64*n)
    (visit_ : k ≤ p+7*m) (clean : w+7*q ≤ 7*k+38) (base : a+(b+432)*56+5000 ≤ r) :
    a*n+1+(16*l+35+1+(16*g+14+(28*l+(b+432)*m)+1+w)) ≤ r*n ∧
      max (q+64*n) (max p (max (p+7*m) k)) ≤ q+456*n := by
  have mul := Nat.mul_le_mul_left (b+432) mass_
  rw [← Nat.mul_assoc] at mul
  have total_ := Nat.mul_le_mul_right n base
  rw [Nat.add_mul,Nat.add_mul _ _ n] at total_
  omega

variable {I J : Inputs} {x : Data} {d : Bool} {t : Params}

theorem linear (pr : Projection x I J t) (src : Sources I x)
    (ok : Placed (x.lane d) (x.lane (!d)) t (cells I d))
    {p q k w : ℕ} (stage : p ≤ q+64*volume I)
    (visit_ : k ≤ p+7*mass (J.side d).toFinset t (cells I d)) (clean : w+7*q ≤ 7*k+38) :
    Origins.rate*volume I+1+(16*size x d+35+1+(effort x I J d t+1+w)) ≤ rate*volume I ∧
    max (q+64*volume I) (max p (max (p+7*mass (J.side d).toFinset t (cells I d)) k)) ≤
      q+456*volume I := by
  have length (b) : (x.lane b).length = Bands.n I b := by
    rw [← List.length_map (f:=Loc.point),src];rfl
  have input : size x d ≤ 8*volume I := by
    rw [size,length,length,Bands.lengths,volume];omega
  have len : (J.side d).toFinset.card ≤ 8*volume I := by
    apply (List.toFinset_card_le _).trans
    rw [← pr.lane,List.length_map]
    exact (Nat.le_add_right _ _).trans input
  have n := count I d
  have m := total ok (J.side d).toFinset
  exact calcBound (volume I) Origins.rate treeRate k _ (size x d) _ p q w rate
    (by unfold volume;omega) input n (by omega) stage visit_ clean (MergerReplace.allowance _).property

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
