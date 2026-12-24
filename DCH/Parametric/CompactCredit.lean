module

public import DCH.Parametric.CompactEpoch
public import DCH.Parametric.TaggedPhase
import Mathlib.Tactic

/-! Convert the bound for a single perturbed replay back to the original
symbolic epoch. Even for an arbitrary insertion order most of the initial
credit is still available at the end of a short epoch. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog
open Kinetic IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical
variable {σ : Type} {ops : Merger.Operations σ} {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {H : Type} {D : ℕ→ℕ} {V : Type} {E : ℕ→ℕ}
  {hs : Merger.Spec ops rep φ C} {A : Instance H D} {hp : VerticalHeap V E}
  {point : ℕ→Point} {tag : Point→ℕ} {j : ℕ}


private theorem combine_compact {w prim raw volume n d j F E : ℕ} (big : 256≤j)
    (small : d≤n) (base : prim≤24000*F*(j+1)*(n+d)) (lines : volume≤56*n*j)
    (work : w≤prim+raw+27*volume+16*n+7*d) (cap : n*j≤E) :
    w≤raw+(110000*F+2000)*E := by
  have a := Nat.mul_le_mul (show j+1≤2*j by omega) (show n+d≤2*n by omega)
  have b := Nat.mul_le_mul_left (24000*F) a
  have c := Nat.mul_le_mul_left F cap
  have pos := Nat.mul_le_mul_left n (show 1≤j by omega)
  nlinarith only [work,base,lines,small,b,c,pos,cap,Nat.zero_le (F*n*j),Nat.zero_le (n*j)]

theorem SymbolicTrace.compact_epoch {s : Dynamic.Local hs hp point tag j}
    {idx ps d sc cs w elapsed prim}
    (r : SymbolicTrace s idx ps d sc cs w elapsed prim) (big : 256≤j) (mon : Monotone E) :
    w≤symbolicFee hs hp*((ps.length+4*j^3)*j+d*(E (j^4))^2) := by
  obtain ⟨η,⟨c⟩⟩ := r.comparison.exists
  have pay := c.history.compact c.separated big mon
  rw [List.length_map] at pay
  have clock := c.dominates.trans (Nat.mul_le_mul_left _ pay)
  let load := (ps.length+4*j^3)*j+d*(E (j^4))^2
  have secondary :
      (ExecSymbolic hp point tag j (Sentinels.Symbolic.empty hp) sc).time≤
        Sentinels.Symbolic.multiplier*(1000000000000*(2*hp.factor+3))*load := by
    simpa only [Dynamic.secondaryFactor,Relabel.both,Nat.add_assoc,Nat.mul_assoc,load] using clock
  have small : d≤ps.length := by have h := r.plain.volume.1.entries.1.counts.2.1;omega
  obtain ⟨_,_,_,_,_,run,_,_,_⟩ := r.plain.witness
  have cost := (epoch_primary_time hs run big).1
  have head : ps.length*j≤load := (Nat.mul_le_mul_right j (Nat.le_add_right ..)).trans
    (Nat.le_add_right ..)
  have lines := r.volume.trans (Nat.mul_le_mul_left (56*ps.length) (epoch_parameters big).2.2.2.1)
  have bound := combine_compact big small cost lines r.work head
  unfold symbolicFee
  rw [Nat.add_assoc, Nat.add_mul]
  exact bound.trans (Nat.add_le_add_right secondary _)

theorem TaggedPhase.compact {b : TicketBook} (s : TaggedPhase hs hp b j)
    (big : 256≤j) (mon : Monotone E) :
    s.spent≤symbolicFee hs hp*((s.count+4*j^3)*j+s.deletes*(E (j^4))^2) := by
  obtain ⟨n,ps,sc,cs,tm,prim,fields,tr,_⟩ := s.history
  have count := tr.plain.volume.1.entries.1.counts.1
  change n.outer.epoch.count=ps.length at count
  rw [fields] at count
  simpa only [TaggedPhase.count,count] using tr.compact_epoch big mon

/-- A common lower bound on the remaining credit. The part of the initial
allowance that can actually be spent is at most quartic in the exponent. -/
theorem TaggedPhase.preserved {b : TicketBook} (s : TaggedPhase hs hp b j)
    (big : 256≤j) (mon : Monotone E) :
    symbolicFee hs hp*(2^j*j)≤s.balance+symbolicFee hs hp*(4*j^4) := by
  have shift : s.allowance + symbolicFee hs hp*(4*j^4) =
      symbolicFee hs hp*((s.count+4*j^3)*j+s.deletes*(E (j^4))^2)+symbolicFee hs hp*(2^j*j) := by
    unfold TaggedPhase.allowance
    ring
  rw [←s.funds big mon] at shift
  have paid := s.compact big mon
  omega

end DCH.Parametric.Outer.Catalog
