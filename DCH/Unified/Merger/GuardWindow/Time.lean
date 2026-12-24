module

public import DCH.Unified.Merger.GuardWindow.Events
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Window
open MergerCharges
variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool} {p : Point} {L : List Point}
    {old new : Finset Point} {x : Window d I loc side p L} {rs : List SearchResult}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

open PointerBridgeSearch (ptrSearchStepClock ptrSearchInitClock)

def volume (x : Window d I loc side p L) (rs : List SearchResult) :=
  x.a.w.size + x.b.w.size + (Queue.departures x.batch.qs rs).length

def unit := ptrSearchStepClock*12 + (ptrSearchInitClock+28)*12 + Renew.localRate*2 + 1200

def retired (x : Window d I loc side p L) :=
  4*(x.a.spent.keys.card+x.b.spent.keys.card)+7*x.pub.ids.length

private theorem estimate (step init rate moves n g k a b v s t r rep saved : ℕ)
    (one : moves+n ≤ 12*v) (two : n ≤ 12*v)
    (three : (a+1)+(b+1) ≤ 2*v) (four : g ≤ a) (five : k ≤ b)
    (cap : saved ≤ 12) (low : 1+rep+a+b ≤ v) :
    51*saved+8+(step*(moves+n)+(init+28)*n+1)+1+
      (4*s+15+(a+1)*rate+3+(47*g+1)+1+(4*t+15+(b+1)*rate+3+(47*k+1)))+
      1+(7*r+4+(49*rep+26)) ≤
    4*(s+t)+7*r+(step*12+(init+28)*12+rate*2+1200)*v := by
  have u := Nat.mul_le_mul_left step one
  have y := Nat.mul_le_mul_left (init+28) two
  have z := Nat.mul_le_mul_right rate three
  rw [← Nat.mul_assoc] at u y
  rw [Nat.add_mul,Nat.mul_comm (2*v),← Nat.mul_assoc] at z
  rw [Nat.add_mul _ 1200,Nat.add_mul _ (rate*2),Nat.add_mul (step*12)]
  omega

theorem ticks (hits : List.Forall₂ Queue.Sound x.batch.qs rs)
    (events : x.batch.qs.length ≤ 2*L.length+12) :
    x.price rs ≤ x.retired + unit*((N) + x.volume rs) := by
  let v := (N) + x.volume rs
  unfold price Batch.Plan.price
  rw [Queue.measured hits]
  apply estimate ptrSearchStepClock ptrSearchInitClock Renew.localRate
    (Queue.departures x.batch.qs rs).length x.batch.qs.length x.a.w.gaps.length
    x.b.w.gaps.length x.a.w.size x.b.w.size v x.a.spent.keys.card x.b.spent.keys.card
    x.pub.ids.length (I.report J).length x.batch.ads.length
  · unfold v volume;omega
  · unfold v volume;omega
  · unfold v volume;omega
  · unfold Renew.Window.size;omega
  · unfold Renew.Window.size;omega
  · exact x.batch.cap
  unfold v volume;omega

def rate (o : ℕ) := unit + o + 81
def premium (o m : ℕ) := rate o*m - unitPrice
def linear (o k m : ℕ) := rate o*(1+k) + 81*(unitPrice+premium o m)

theorem paid {A B : Finset Point} {k m o fee trees reserve post : ℕ}
    (edit : LegalReplace I side p L) (keep : BridgeCode.PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (hits : List.Forall₂ Queue.Sound x.batch.qs rs) (events : x.batch.qs.length ≤ 2*L.length+12)
    (cover : x.volume rs ≤ k*(N)+m*(A.card+B.card))
    (tree : TreeBill reserve post trees fee) (locality : x.retired+fee ≤ o*((N)+x.volume rs)) :
    x.price rs + trees + priced (premium o m) J new post ≤
      priced (premium o m) I old reserve + linear o k m*(N) := by
  have bill := ticks hits events
  have drop := Ledger.pay edit keep left right
  have balance : x.price rs + fee + credit J new factor ≤
      credit I old factor + rate o*((N)+x.volume rs) := by
    rw [rate,Nat.add_mul,Nat.add_mul];omega
  have gain := Nat.mul_le_mul_left (rate o) (Nat.add_le_add_left cover (N))
  rw [← Nat.add_assoc (N) (k*_) _,show (N)+k*(N) = (1+k)*(N) by rw [Nat.add_mul,Nat.one_mul],
    Nat.mul_add _ _ (m*_),← Nat.mul_assoc _ (1+k),← Nat.mul_assoc _ m] at gain
  have bound : x.price rs + fee + credit J new factor ≤ credit I old factor +
      rate o*(1+k)*(N)+rate o*m*(A.card+B.card) := by omega
  have room : rate o*m+0 ≤ unitPrice+premium o m := by unfold premium;omega
  have ledger := Ledger.paid_scaled edit keep left right bound (TreeBill.idle 0)
    (base:=0) (per:=0) (Nat.zero_le _) room
  simp only [Nat.add_zero] at ledger
  unfold TreeBill at tree
  unfold linear priced potential at *
  omega

end Window

end DCH.Unified.Merger.GuardWindow
