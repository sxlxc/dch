module

public import DCH.Merger.Machine.ReverseDualRun
public import DCH.Merger.Machine.ReplaceCompleteCall

/-! One potential pays for both phases, marginal refinement, and publication on either input. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

def dualPotential (I : Inputs) (d : Bool) (u w : Finset Point) (x y csp scale : ℕ) :=
  replacementPotential I d u w x y csp scale+
    58*columnPotential (I.side (!d)).toFinset (I.side d).toFinset

theorem dualPotential_swap (I : Inputs) (d : Bool) (u w : Finset Point) (x y csp scale : ℕ) :
    dualPotential I d u w x y csp scale=dualPotential I (!d) w u y x csp scale := by
  unfold dualPotential
  rw [replacementPotential_swap I d,columnPotential_swap,Bool.not_not]

def dualScale (scale : ℕ) := streamScale (callbackScale (scale+466+476+9956))

def dualConstant (csp scale : ℕ) := replacementConstant csp scale+85710

def dualScratch (I : Inputs) (d : Bool) (entry effort len : ℕ) :=
  526*effort+entry+58*columnPotential (I.side (!d)).toFinset (I.side d).toFinset+179*len+96142

theorem dual_settle {u w u' w' : Finset Point} {x y x' y' csp scale previous effort time work output : ℕ}
    (direct : previous+466*effort+time+replacementPotential (J) d u' w' x' y' csp scale≤
      replacementPotential I d u w x y csp scale+replacementConstant csp scale*(1+L.length+output))
    (back : work+58*columnPotential (I.side (!d)).toFinset ((J).side d).toFinset≤
      466*effort+58*columnPotential (I.side (!d)).toFinset (I.side d).toFinset+179*L.length+85710) :
    previous+(work+time)+dualPotential (J) d u' w' x' y' csp scale≤
      dualPotential I d u w x y csp scale+dualConstant csp scale*(1+L.length+output) := by
  unfold dualPotential dualConstant
  rw [fixedSide,Nat.add_mul]
  omega

end DCH.Merger.Physical.PaperReplace
