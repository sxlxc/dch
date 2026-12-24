module
public import DCH.Unified.Merger.SpineBack.Routine
public import DCH.Unified.Merger.MergerCharges.Space
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open DisjointCoreBack DisjointCoreFront MergerCharges
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (values delivered Returned)

variable {d : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {q : Point}
  {side flip : Bool} {L : List Point} {u u' : Name} {p : Plan}
  {k workFront workTP : ℕ} {f : Heap} {w : Window}

open TieBookWrapper (volume delivered_size)
open MergerReplace

theorem rateCaps {x y n scale} (fees : SpineFees I J L x y workFront workTP n scale) :
    fees.locality ≤ C_back ∧ fees.multiplicity ≤ C_back := by
  have pos : 0 < backRate := by unfold backRate;omega
  have one := Nat.le_mul_of_pos_left (2+fees.locality) pos
  have two := Nat.le_mul_of_pos_left fees.multiplicity pos
  have a := fees.packet
  have b := fees.room
  have c : C_core + 4096*(unitPrice + rate_sp*treeRate + backRate) ≤ basePrice :=
    (MergerReplace.allowance _).property
  unfold C_back
  omega

theorem slabs (a : SpineBackInput d r I K side q L J G flip u u' k workFront workTP p f w) :
    p.left.space + p.right.space ≤ 6*C_back*(volume I+L.length) := by
  obtain ⟨t,qs,rs,_,done⟩ := joinSites_runs a.toStages
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨fees⟩,_⟩ := a.rows _ _ _ done
  obtain ⟨edit,e⟩ := ordinaryEdit a.edit
  subst J
  have count := charges_space fees.left.charges fees.right.charges
  have out := report_space (I:=I) (side:=side) (p:=q) (L:=L)
  obtain ⟨one,two⟩ := rateCaps fees
  have costs := fees.cover.trans (Nat.add_le_add (Nat.mul_le_mul_right _ one)
    (Nat.mul_le_mul_right _ two))
  rw [←Nat.mul_add] at costs
  have cap := costs.trans (Nat.mul_le_mul_left C_back
    (show units I (I.replace side q L) L + (fees.A.card+fees.B.card) ≤
      3*(volume I+L.length) by unfold units volume;omega))
  rw [Nat.mul_left_comm] at cap
  rw [Nat.mul_assoc]
  unfold Plan.units renewalSize at cap
  unfold Slab.Plan.space
  omega

theorem peak (a : SpineBackInput d r I K side q L J G flip u u' k workFront workTP p f w) {n : ℕ}
    (start : p.start.size ≤ C_back*n+f.keys.card)
    (enough : volume I+L.length ≤ 2*n) :
    p.size+(delivered I J q).length ≤ C_spine_back*n+f.keys.card := by
  have cuts := (slabs a).trans (Nat.mul_le_mul_left _ enough)
  rw [Nat.mul_assoc,Nat.mul_left_comm C_back] at cuts
  have jobs := schedule_bound a.edit a.events
  obtain ⟨_,e⟩ := ordinaryEdit a.edit
  subst J
  have out := (delivered_size I (I.replace side q L) q).trans
    (Nat.add_le_add_left report_space _)
  have big := Nat.mul_le_mul_right n (show 81 ≤ C_back by unfold C_back;omega)
  rw [C_spine_back,Nat.mul_assoc]
  unfold Plan.size volume at *
  omega

end DCH.Unified.Merger.SpineBack
