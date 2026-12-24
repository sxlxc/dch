module
public import DCH.Unified.Merger.DisjointCoreBack.Consumed
public import DCH.Unified.Merger.DisjointCoreBack.Work
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DCH.Merger.Physical BridgeCode MergerReplace MergerCharges CertRefine
open GuardWindow Queue DisjointCoreFront
open TieBookWrapper (delivered)

def basePrice := (allowance (C_core + 4096*(unitPrice + rate_sp*treeRate + backRate))).val
def C_back := basePrice + 81 + 81*(unitPrice+extra_core)
abbrev units (I J : Inputs) (L : List Point) := 1 + L.length + (I.report J).length

structure Fees (I J : Inputs) (L : List Point) (x y : Data)
    (frontWork phaseWork localUnits : ℕ) where
  A : Finset Point
  B : Finset Point
  keep : PreservesSelections I J x.selected y.selected
  left : consumedOrigins I J L x.selected y.selected false A
  right : consumedOrigins I J L x.selected y.selected true B
  ops : List (ℕ × ℕ)
  trace : TreeBill.Trace x.reserve y.reserve ops
  cap : ℕ
  fee : ∀ op ∈ ops, op.2 ≤ cap
  base : ℕ
  per : ℕ
  calls : ops.length ≤ base*units I J L + per*(A.card+B.card)
  prior : ℕ
  priorPer : ℕ
  other : frontWork+phaseWork ≤ (ops.map Prod.fst).sum +
    (prior*units I J L + priorPer*(A.card+B.card))
  locality : ℕ
  multiplicity : ℕ
  cover : localUnits ≤ locality*units I J L + multiplicity*(A.card+B.card)
  packet : prior + backRate*(2+locality) + cap*base ≤ basePrice
  room : priorPer + backRate*multiplicity + cap*per ≤ 4096*(unitPrice+rate_sp*treeRate)

private theorem telescope {k z n rate d m c u v a b old new : ℕ}
    (cost : z ≤ rate*(2*n+d)) (cover : d ≤ m*n+c*k)
    (drop : new+k+v ≤ old+1+81*u) (nn : n = 1+u+v) :
    a*n+b*k+z+new ≤ old+(a+rate*(2+m)+81)*n+(b+rate*c)*k := by
  have bound := cost.trans (Nat.mul_le_mul_left rate (Nat.add_le_add_left cover _))
  rw [← Nat.add_assoc,← Nat.add_mul,Nat.mul_add rate,← Nat.mul_assoc,← Nat.mul_assoc] at bound
  rw [Nat.add_mul _ 81,Nat.add_mul a,Nat.add_mul b]
  omega

private theorem combine {f t other w z k k' a b c n : ℕ}
    (prior : f+t ≤ z+other)
    (paid : other+w+z+k' ≤ k+(a+81+b+c)*n)
    {base : ℕ} (cover : a+b ≤ base) :
    f+t+w+k' ≤ k+(base+81+c)*n := by
  have le := Nat.mul_le_mul_right n (show a+81+b+c ≤ base+81+c by omega)
  omega

private theorem settle {I : Inputs} {q : Point} {side : Bool} {L : List Point}
    {old new A B : Finset Point} {before after_ frontWork phaseWork w d : ℕ}
    {ops : List (ℕ × ℕ)} {cap base per prior priorPer locality multiplicity rate budget : ℕ}
    (e : LegalReplace I side q L)
    (keep : PreservesSelections I (I.replace side q L) old new)
    (l : Ledger.Charges I (I.replace side q L) L old new false A)
    (r : Ledger.Charges I (I.replace side q L) L old new true B)
    (trace : TreeBill.Trace before after_ ops)
    (fee : ∀ op ∈ ops, op.2 ≤ cap)
    (calls : ops.length ≤ base*units I (I.replace side q L) L + per*(A.card+B.card))
    (other : frontWork+phaseWork ≤ (ops.map Prod.fst).sum +
      (prior*units I (I.replace side q L) L + priorPer*(A.card+B.card)))
    (cover : d ≤ locality*units I (I.replace side q L) L + multiplicity*(A.card+B.card))
    (packet : prior + rate*(2+locality) + cap*base ≤ budget)
    (room : priorPer + rate*multiplicity + cap*per ≤ 4096*(unitPrice+rate_sp*treeRate))
    (work : w ≤ rate * (2*units I (I.replace side q L) L+d)) :
    frontWork+phaseWork+w + priced extra_core (I.replace side q L) new after_ ≤
      priced extra_core I old before + (budget+81+81*(unitPrice+extra_core))*units I (I.replace side q L) L := by
  unfold units at *
  have drop := Ledger.pay e keep l r
  have tick := telescope (a:=prior) (b:=priorPer) work cover drop rfl
  have paid := core_paid_trace e keep l r tick trace fee calls room
  exact combine other paid packet

theorem settlement {p : Plan} {I J : Inputs} {q : Point} {side flip : Bool}
    {K G : Finset Point} {L : List Point} {x y : Data} {frontWork phaseWork : ℕ}
    {qs rs H} (e : PerturbedEdit I K side q L J G flip) (a : Joined p qs rs H)
    (le : p.events.length ≤ 2*L.length+12)
    (f : Fees I J L x y frontWork phaseWork (p.units qs rs)) :
    frontWork+phaseWork+p.work rs (delivered I J q).length + priced extra_core J y.selected y.reserve ≤
      priced extra_core I x.selected x.reserve + C_back*(units I J L) := by
  obtain ⟨edit,rfl⟩ := ordinaryEdit e
  exact settle edit f.keep f.left.charges f.right.charges f.trace f.fee f.calls f.other
    f.cover f.packet f.room (a.work q I _ le)

end DCH.Unified.Merger.DisjointCoreBack
