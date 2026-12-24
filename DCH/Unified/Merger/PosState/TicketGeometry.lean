module

public import DCH.Unified.Merger.CertRefine.PerturbBridge
import Mathlib.Tactic

/-! Geometric data shared by the positional state and padded tie handling. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open DCH.Merger PerturbCmp

/-- The geometric inputs of the ticket builder for one internal edit. -/
structure TicketStep (I : Inputs) (side : Bool) (p : Point) (L : List Point) (J : Inputs) :
    Prop where
  legal : I.Legal
  edit : LegalReplace I side p L
  result : I.replace side p L = J
  before : GeneralPosition I.points
  after : GeneralPosition J.points
  apart : Disjoint I.left.toFinset I.right.toFinset
  apart' : Disjoint J.left.toFinset J.right.toFinset

def painted (t : Params) (I : Inputs) (H : Finset Point) : Inputs :=
  let A := (Tie.guards t.1).pad I
  ⟨A.left.map (fun p => Tie.image t.2 (Tie.mark H false p)),
   A.right.map (fun p => Tie.image t.2 (Tie.mark H true p))⟩

theorem painted_eq {U : Finset Point} {t : Params} (I : Inputs) (H : Finset Point)
    {C : Tie.Coding U} (hc : C.send = Tie.image t.2) :
    painted t I H = C.paint H ((Tie.guards t.1).pad I) := by
  simp [painted,Tie.Coding.paint,Tie.Coding.cell,Function.comp_def,hc]

end DCH.Unified.Merger.PosState
