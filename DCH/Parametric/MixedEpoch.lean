module

public import DCH.Parametric.BarrierPrice
public import DCH.Parametric.TraceWork

/-! Fixed-size epoch of the arbitrary-time heap. Insertion pays one
logarithmic term and deletion pays the additional squared deletion
cost of a secondary with historical size at most the fourth power of
the epoch exponent. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.Dynamic
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}

def secondaryFactor (hp : VerticalHeap V E) := 1000000000000*(hp.factor+1)

theorem CostTrace.priced_work {s : Dynamic hs A hp point tag j} {ps d cs t prim} (r : CostTrace s ps d cs t prim)
    (gen : PairSeparated (↑ps.toFinset : Set Point)) (big : 256≤j) (mon : Monotone E) :
    t ≤ prim+secondaryFactor hp*((ps.length+2^j)*j+d*(E (j^4))^2) ∧
    (SecondaryCall.run hp point tag j (Maintenance.start hp) cs).time≤secondaryFactor hp*((ps.length+2^j)*j+d*(E (j^4))^2) := by
  let n := ps.length
  let born := (cs.map SecondaryCall.chunks).sum
  let volume := (cs.map (SecondaryCall.volume tag)).sum
  let F := E (j^4)
  let failed := SecondaryCall.sumFails hp point tag j (Maintenance.start hp) cs
  let raw := (SecondaryCall.run hp point tag j (Maintenance.start hp) cs).time
  obtain ⟨vol,erased⟩ := r.volume
  have reach := vol.entries.1
  have del : d≤n := by have size := reach.counts.2.1;omega
  have ⟨forced,issues,_⟩ := r.forced big (barrierCount j F)
  have cost := r.secondary_work gen big mon
  have bill := secondary_bill hp tag big cs n d failed del issues vol.linear erased forced
  have rel := r.work
  have cc := r.call_count
  have nCalls : cs.length≤4*n := by change _≤2*(n+d) at cc;omega
  have c := hp.factor
  have pieces : 2*born+2^j ≤ 28*n+2^j := by
    change born≤7*(n+d) at issues;omega
  have check := Nat.mul_le_mul_right j (Nat.mul_le_mul_left (1100001*(800*hp.factor+4000)) pieces)
  have h := (epoch_parameters big).2.2.2.1
  have lines := vol.linear.trans (Nat.mul_le_mul_left (56*n) h)
  change volume≤56*n*j at lines
  have positive := Nat.mul_le_mul_left n (show 1≤j by omega)
  change raw≤(1100001*(800*hp.factor+4000))*(2*born+2^j)*j+_ at cost
  change _≤2000000*(hp.factor+1)*(n*j+d*F^2)+6*cs.length at bill
  change t≤prim+raw+17*volume+14*n+4*d at rel
  change t≤prim+1000000000000*(hp.factor+1)*((n+2^j)*j+d*F^2) ∧ raw≤1000000000000*(hp.factor+1)*((n+2^j)*j+d*F^2)
  constructor <;> nlinarith only [cost,bill,rel,nCalls,check,lines,positive,del,Nat.zero_le (hp.factor*n*j),Nat.zero_le (hp.factor*2^j*j),
    Nat.zero_le (hp.factor*d*F^2),Nat.zero_le (2^j*j),Nat.zero_le (d*F^2),Nat.zero_le (n*j)]

theorem CostTrace.overhead {s : Dynamic hs A hp point tag j} {ps d cs t prim} (r : CostTrace s ps d cs t prim)
    (gen : PairSeparated (↑ps.toFinset : Set Point)) (big : 256≤j) (mon : Monotone E) :
    t ≤ prim+secondaryFactor hp*((ps.length+2^j)*j+d*(E (j^4))^2) := (r.priced_work gen big mon).1

def fixedFactor (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) := secondaryFactor hp+
  100000*((historicalKineticHeap (BlockState.primary hs)).factor+(BlockState.primary hs).factor+1)

/-- Includes the primary joins and deletions, chunk repair, actual
mutable splits and secondary operations, and publication/purge work. -/
theorem CostTrace.fixed_epoch {s : Dynamic hs (historicalKineticHeap (BlockState.primary hs)) hp point tag j} {ps d cs t prim}
    (r : CostTrace s ps d cs t prim) (gen : PairSeparated (↑ps.toFinset : Set Point)) (big : 256≤j) (mon : Monotone E) :
    t ≤ fixedFactor hs hp*((ps.length+2^j)*j+d*(E (j^4))^2) := by
  let n := ps.length
  let f := (historicalKineticHeap (BlockState.primary hs)).factor+(BlockState.primary hs).factor+1
  obtain ⟨_,base,w,hist,empty,run,_,_,_⟩ := r.witness
  obtain ⟨outer,_⟩ := epoch_primary_time hs run big
  have overhead := r.overhead gen big mon
  have del : d≤n := by have count := r.volume.1.entries.1.counts.2.1;omega
  have simple : (j+1)*(n+d)≤4*(n*j) := by
    exact (Nat.mul_le_mul (show j+1≤2*j by omega) (show n+d≤2*n by omega)).trans_eq (by ring)
  have total := Nat.mul_le_mul_left (24000*f) simple
  change prim≤24000*f*(j+1)*(n+d) at outer
  change t≤prim+secondaryFactor hp*((n+2^j)*j+d*(E (j^4))^2) at overhead
  change t≤(secondaryFactor hp+100000*f)*((n+2^j)*j+d*(E (j^4))^2)
  nlinarith only [outer,total,overhead,Nat.zero_le (f*n*j),Nat.zero_le (f*2^j*j),Nat.zero_le (f*d*(E (j^4))^2)]

end DCH.Parametric.Outer.Catalog.Dynamic
