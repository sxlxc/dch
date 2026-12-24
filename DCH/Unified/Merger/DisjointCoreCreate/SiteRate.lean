module
public import DCH.Unified.Merger.DisjointCoreCreate.SiteVisitor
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

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Name volume Split)
open Bridge SymbolicCreate
namespace Log

variable {x : Data} {I J : Inputs} {d : Directory} {f h g : Heap} {s t y : Bank}
  {L : Lists} {u : Name} {p q : Loc} {τ : Params}

def weight (J : Inputs) (τ : Params) (r : ℕ) (e : Loc × Loc) :=
  r*(3*(Find.rank J τ e.2-Find.rank J τ e.1)+2)+154

theorem tally (J : Inputs) (r : ℕ) (p : Loc) (ps : List Loc) (a : Back.Sorted τ (p::ps)) :
    ((mixedFrom p ps).map (weight J τ r)).sum ≤
      r*(3*(J.points.card-Find.rank J τ p)+2*ps.length)+154*ps.length := by
  induction ps generalizing p with
  | nil => simp [mixedFrom]
  | cons q qs ih =>
    have b := List.pairwise_cons.mp a
    have le := Find.mono J (b.1 _ List.mem_cons_self).le
    have cap : Find.rank J τ q ≤ J.points.card := by unfold Find.rank Archive.beforeCount;exact Finset.card_filter_le ..
    have eq : 3*(J.points.card-Find.rank J τ p)+2*(q::qs).length =
        (3*(Find.rank J τ q-Find.rank J τ p)+2)+(3*(J.points.card-Find.rank J τ q)+2*qs.length) := by
      simp only [List.length_cons];omega
    rw [eq,Nat.mul_add r,List.length_cons,mixedFrom]
    specialize ih q b.2
    split
    · omega
    simp only [List.map_cons,List.sum_cons,weight, List.length_cons] at *;omega

def rate := (MergerReplace.allowance (Find.rate*40+1500)).val

theorem bound (m : MarkedState d I f s x u h) (pr : Projection x I J τ)
    (eq : x.hull.map (Loc.eval τ) = J.visible) :
    25*x.hull.length+11+((mixed x.hull).map (due J τ)).sum ≤ rate*volume I ∧
    6*(mixed x.hull).length ≤ 48*volume I := by
  have hull : x.hull.length ≤ x.all.length := by
    have sub : (ids x.hull).toFinset ⊆ (ids x.all).toFinset :=
      fun _ w => List.mem_toFinset.mpr ((List.map_subset _ m.body.hull) (List.mem_toFinset.mp w))
    have le := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
    rwa [ids,List.toFinset_card_of_nodup m.body.simple,List.length_map,ids,List.length_map] at le
  have input : x.all.length ≤ 8*volume I := by
    have l := congrArg List.length (m.sources false)
    have r := congrArg List.length (m.sources true)
    simp [source,wrap] at l r
    rw [Data.all,List.length_append,volume];omega
  have card : J.points.card ≤ x.all.length := by
    have le (b) : (J.side b).toFinset.card ≤ (x.lane b).length := by
      rw [← pr.lane];simpa using List.toFinset_card_le ((x.lane b).map (Loc.eval τ))
    rw [Data.all,List.length_append]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (le false) (le true))
  have := mixed_length x.hull
  refine ⟨?_,by omega⟩
  have pos : 1 ≤ volume I := by unfold volume;omega
  have ord := upperChain_increasing J.points
  change J.visible.Pairwise _ at ord
  rw [← eq,List.pairwise_map] at ord
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (MergerReplace.allowance (Find.rate*40+1500)).property)
  rw [Nat.add_mul (Find.rate*40),Nat.mul_assoc Find.rate]
  cases e : x.hull with
  | nil => simp only [mixed,List.map_nil,List.sum_nil,List.length_nil];omega
  | cons p ps =>
    rw [e] at ord hull
    simp only [List.length_cons] at hull ⊢
    have le := tally (τ:=τ) J Find.rate p ps ord
    have lim := Nat.mul_le_mul_left Find.rate (show 3*(J.points.card-Find.rank J τ p)+
      2*ps.length ≤ 40*volume I by omega)
    change 25*(ps.length+1)+11+((mixedFrom p ps).map (weight J τ Find.rate)).sum ≤ _
    omega

end Log
end DCH.Unified.Merger.DisjointCoreCreate
