module

public import DCH.Parametric.CatalogFrame
import Mathlib.Tactic

/-! A singleton is published before the first full rank is retired.
The digit sum before a legal insertion leaves room for this transient
block in the very same fourth-power secondary-capacity bound. -/

@[expose] public section
namespace DCH.Blocks

theorem digit_capacity {g : ℕ} (hg : 2≤g) (rs : List ℕ) (normal : normalized g rs) :
    rs.sum ≤ (g-1)*rs.length ∧
      (rs.sum=(g-1)*rs.length → weight g rs+1=g^rs.length) := by
  induction rs with
  | nil => simp [weight]
  | cons a rs ih =>
    have small := normal a List.mem_cons_self
    obtain ⟨cap,full⟩ := ih (fun c m => normal c (List.mem_cons_of_mem _ m))
    simp only [List.sum_cons,List.length_cons,Nat.mul_succ]
    refine ⟨by omega,?_⟩
    intro all
    have top : a+1=g := by omega
    have rest := full (by omega)
    change a+g*weight g rs+1=g^(rs.length+1)
    rw [pow_succ,←rest]; nlinarith only [top]

end DCH.Blocks

namespace DCH.Kinetic

theorem epoch_spare {j n : ℕ} (hj : 256≤j) (room : n+1≤2^(j+1)) :
    (Blocks.schedule (degree j) n).sum+1≤blockCap j := by
  let g := degree j
  let l := degreeLog j
  let h := rankBudget j
  let xs := Blocks.schedule g n
  have pos := (epoch_scales hj).1
  have hg : 2≤g := Nat.pow_le_pow_right (by decide : 0<2) pos
  obtain ⟨normal,weight⟩ := Blocks.schedule_spec hg n
  obtain ⟨sum,full⟩ := Blocks.digit_capacity hg xs normal
  have count := (Blocks.rank_bound hg n).1
  have log : Nat.log g n≤(j+1)/l := by
    have r := Nat.log_mono_right (b:=g) (show n≤2^(j+1) by omega)
    simpa [g,degree,Nat.log_pow_left,Nat.log_pow (by decide : 1<2),l] using r
  have length : xs.length≤h := by change xs.length ≤ 1+(j+1)/l; change xs.length≤1+Nat.log g n at count; omega
  change xs.sum+1≤(g-1)*h
  by_contra! no
  have bounds := Nat.mul_le_mul_left (g-1) length
  have eq : xs.length=h := by
    by_contra! ne
    have strictly := Nat.mul_lt_mul_of_pos_left (show xs.length<h by omega) (show 0<g-1 by omega)
    omega
  have power := full (by omega)
  change Blocks.weight g xs=n at weight
  rw [weight,eq] at power
  have exp : j+1 < l*h := by
    change j+1 < l*(1+(j+1)/l)
    have up := Nat.lt_mul_div_succ (j+1) (show 0<l from pos)
    simpa [Nat.add_comm,Nat.mul_comm] using up
  have strict : (2:ℕ)^(j+1)<g^h := by
    change 2^(j+1)<(2^l)^h
    rw [←pow_mul]; exact Nat.pow_lt_pow_right (by decide) exp
  omega

end DCH.Kinetic
