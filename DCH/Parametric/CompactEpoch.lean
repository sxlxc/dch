module

public import DCH.Parametric.SeparatedEpoch
public import DCH.IntervalTree.EndpointCompact
import Mathlib.Tactic

/-! A bound on the actual line-index trace independent of the exponential
initial reserve in the amortized epoch interface. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Dynamic
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}


private theorem combined {j n del f raw cost born calls failed : ℕ}
    (big : 256≤j) (small : del≤n) (chunks : born≤7*(n+del)) (commands : calls≤2*(n+del))
    (exec : raw≤1100001*(800*f+4000)*(2*born+4*j^3)*j+failed)
    (charges : failed≤2000000*(f+1)*(n*j+del*cost^2)+6*calls) :
    raw≤1000000000000*(f+1)*((n+4*j^3)*j+del*cost^2) := by
  have count := Nat.mul_le_mul_left n (show 1≤j by omega)
  have bySize := Nat.mul_le_mul_right j (Nat.mul_le_mul_left (1100001*(800*f+4000))
    (show 2*born+4*j^3≤28*n+4*j^3 by omega))
  nlinarith only [exec,charges,count,bySize,commands,small,Nat.zero_le (f*n*j),
    Nat.zero_le (f*j^4),Nat.zero_le (f*del*cost^2),Nat.zero_le (del*cost^2),Nat.zero_le (n*j),
    Nat.zero_le (j^4)]

theorem CostTrace.compact {s : Dynamic hs A hp point tag j} {ps d cs t prim}
    (r : CostTrace s ps d cs t prim) (gen : PairSeparated (↑ps.toFinset : Set Point))
    (big : 256≤j) (mon : Monotone E) :
    (SecondaryCall.run hp point tag j (Maintenance.start hp) cs).time ≤
      secondaryFactor hp*((ps.length+4*j^3)*j+d*(E (j^4))^2) := by
  obtain ⟨vol,erased⟩ := r.volume
  obtain ⟨count,live,_,_⟩ := vol.entries.1.counts
  have cap : ps.length≤2^(j+1) := count ▸ s.outer.epoch.capacity
  have small : d≤ps.length := by omega
  obtain ⟨forced,issues,_⟩ := r.forced big (barrierCount j (E (j^4)))
  have bound : 2*(cs.map SecondaryCall.chunks).sum≤2^(j+6) := by
    rw [pow_succ] at cap
    rw [pow_add,show (2:ℕ)^6=64 by decide]
    omega
  have cost := (r.legal gen).history.compact big mon bound
  have bill := secondary_bill hp tag big cs ps.length d _ small issues vol.linear erased forced
  exact combined big small issues ((Nat.le_add_right ..).trans r.call_count) cost bill

end DCH.Parametric.Outer.Catalog.Dynamic
