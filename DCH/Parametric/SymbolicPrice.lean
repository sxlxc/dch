module

public import DCH.Parametric.SymbolicClock

/-! The two-heap comparison run pays the actual symbolic work. The
comparison heap's factor is independent of the chosen infinitesimal
or order isomorphism. Primary and stream construction costs are those
of the unperturbed execution. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {V : Type} {E : ℕ→ℕ} {hs : Merger.Spec ops rep φ C} {hp : VerticalHeap V E}

def symbolicFee (hs : Merger.Spec ops rep φ C) (hp : VerticalHeap V E) :=
  Sentinels.Symbolic.multiplier*(1000000000000*(2*hp.factor+3))+
    110000*((Dynamic.OptimalPrimary hs).factor+(BlockState.primary hs).factor+1)+2000

theorem SymbolicTrace.fixed_epoch {point tag j} {s : Dynamic.Local hs hp point tag j} {idx ps d sc cs w elapsed prim}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim) (big : 256≤j)
    (shadow : (ExecSymbolic hp point tag j (Sentinels.Symbolic.empty hp) sc).time ≤
      Sentinels.Symbolic.multiplier*(1000000000000*(2*hp.factor+3))*((ps.length+2^j)*j+d*(E (j^4))^2)) :
    w≤symbolicFee hs hp*((ps.length+2^j)*j+d*(E (j^4))^2) := by
  let f := (Dynamic.OptimalPrimary hs).factor+(BlockState.primary hs).factor+1
  let n := ps.length
  have real_ := r.plain
  obtain ⟨_,base,_,_,_,run,_,_,_⟩ := real_.witness
  have outer := (epoch_primary_time hs run big).1
  have del : d≤n := by have size := real_.volume.1.entries.1.counts.2.1;omega
  have tight := (epoch_parameters big).2.2.2.1
  have vol := r.volume.trans (Nat.mul_le_mul_left (56*n) tight)
  have small : (j+1)*(n+d)≤4*(n*j) :=
    (Nat.mul_le_mul (show j+1≤2*j by omega) (show n+d≤2*n by omega)).trans_eq (by ring)
  have weighted := Nat.mul_le_mul_left (24000*f) small
  have nlog := Nat.mul_le_mul_left n (show 1≤j by omega)
  have work := r.work
  change prim≤24000*f*(j+1)*(n+d) at outer
  change w≤prim+_+27*(cs.map (SecondaryCall.volume tag)).sum+16*n+7*d at work
  change _≤Sentinels.Symbolic.multiplier*(1000000000000*(2*hp.factor+3))*((n+2^j)*j+d*(E (j^4))^2) at shadow
  change w≤(Sentinels.Symbolic.multiplier*(1000000000000*(2*hp.factor+3))+110000*f+2000)*((n+2^j)*j+d*(E (j^4))^2)
  nlinarith only [work,shadow,outer,weighted,nlog,vol,del,Nat.zero_le (f*n*j),Nat.zero_le (f*2^j*j),Nat.zero_le (f*d*(E (j^4))^2),
    Nat.zero_le (2^j*j),Nat.zero_le (d*(E (j^4))^2),Nat.zero_le (n*j)]

theorem SymbolicTrace.shadow_price {point tag j} {s : Dynamic.Local hs hp point tag j} {idx ps d sc cs w elapsed prim}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim) (big : 256≤j) (mon : Monotone E)
    {τ : Type} {ops' : Merger.Operations τ} {rep' : τ→Merger.Inputs→Merger.LocatorTable→Prop} {φ' C'}
    {hs' : Merger.Spec ops' rep' φ' C'} {K : Type} {B : ℕ→ℕ} {A' : Instance K B}
    (e : Columns.Dictionary.Key ≃o Columns.Dictionary.Key) {getPoint getTag}
    {t : Dynamic hs' A' (Relabel.both hp e.toOrderEmbedding) getPoint getTag j} {qs calls time primary}
    (tr : Dynamic.CostTrace t qs d calls time primary) (len : qs.length=ps.length)
    (sep : PairSeparated (↑qs.toFinset : Set Point))
    (dominates : (ExecSymbolic hp point tag j (Sentinels.Symbolic.empty hp) sc).time≤Sentinels.Symbolic.multiplier*
      (SecondaryCall.run (Relabel.both hp e.toOrderEmbedding) getPoint getTag j (Maintenance.start (Relabel.both hp e.toOrderEmbedding)) calls).time) :
    w≤symbolicFee hs hp*((ps.length+2^j)*j+d*(E (j^4))^2) := by
  apply r.fixed_epoch big
  have pay := (tr.priced_work sep big mon).2
  rw [len] at pay
  have mul := dominates.trans (Nat.mul_le_mul_left _ pay)
  simpa only [Dynamic.secondaryFactor,Relabel.both,Nat.add_assoc,Nat.mul_assoc] using mul

end DCH.Parametric.Outer.Catalog
