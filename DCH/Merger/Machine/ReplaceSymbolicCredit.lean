module

public import DCH.Merger.Machine.ReplaceSymbolicToll

import Mathlib.Tactic

/-! Extra potential for the tagged bridge implementation. The selection premium in the bridge departure estimate can be set to zero, so this account depends only on the two sources, independently of orientation and certificate choices. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}
namespace Online.Search
open Tie (Payload)
open BridgeCode (Reg)
variable {s : Setting} {D : Finset Payload}
variable {was : Storage} {t v : BridgeCode.Mem} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {room : Point→Bool→ℕ}
  {dir : ℕ} {addr : Tagged→ℕ} {h : Storage}

def totalScale := 1+2*surcharge

def credit (I : Inputs) := totalScale*(bridgePotential I ∅ 0*potentialScale)
def initialRate := totalScale*(3*potentialScale)
def editRate := totalScale*(fixedCost 4+20*perTicket 4+21*searchCost 0+16*potentialScale)

theorem credit_le (I : Inputs) : credit I≤ initialRate*(I.left.length+I.right.length) := by
  have raw := certificatePotential_le I.left.toFinset I.right.toFinset ∅ ∅ 0
  have len := Nat.add_le_add (List.toFinset_card_le I.left) (List.toFinset_card_le I.right)
  have cap : bridgePotential I ∅ 0≤(I.left.length+I.right.length)*3 :=
    raw.trans (Nat.mul_le_mul_right 3 len)
  calc
    credit I ≤ totalScale*((I.left.length+I.right.length)*3*potentialScale) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cap)
    _ = _ := by unfold initialRate;ring

private theorem absorb {j t pre post a b c n scale f : ℕ}
    (bound : j≤f*t)
    (paid : t+post*scale≤a+(2*n+20)*b+(2*n+21)*c+(pre+n*(0+4)+16)*scale) :
    j+f*(post*scale)≤f*(pre*scale)+f*(a+20*b+21*c+16*scale)*(1+n) := by
  have aux : t+post*scale≤pre*scale+(a+20*b+21*c+16*scale)*(1+n) := by
    refine paid.trans ?_
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.zero_add,Nat.mul_assoc]
    nlinarith only [Nat.zero_le (a*n),Nat.zero_le (b*n),Nat.zero_le (c*n),Nat.zero_le (scale*n)]
  rw [Nat.mul_assoc f,←Nat.mul_add]
  exact le_trans (Nat.add_le_add_right bound _) (by rw [←Nat.mul_add];exact Nat.mul_le_mul_left f aux)

theorem amortized {k j : ℕ} (cost : j≤totalScale*k)
    (bill : k+bridgePotential Y ∅ 0*potentialScale≤fixedCost 4+(2*L.length+20)*perTicket 4+
      (2*L.length+21)*searchCost 0+(bridgePotential I ∅ 0+L.length*(0+4)+16)*potentialScale) :
    j+credit Y≤credit I+editRate*(1+L.length) := absorb cost bill

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
