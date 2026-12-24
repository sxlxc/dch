module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Run
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open DCH.Merger DisjointCoreBack

/-- Charge extra hardware work to the phase using the existing fee certificate's
remaining allowance. The tree trace, locality, and per-origin charges carry over. -/
def SpineFees.addPhase {I J : Inputs} {L : List Point} {x y : DisjointCore.Data}
    {front phase n scale extra : ℕ} (fees : SpineFees I J L x y front phase n scale)
    (pay : front + (phase + extra) ≤ (fees.ops.map Prod.fst).sum +
      (fees.prior * units I J L + fees.priorPer * (fees.A.card + fees.B.card))) :
    SpineFees I J L x y front (phase+extra) n scale :=
  { fees with toFees := { fees.toFees with other := pay } }

end DCH.Unified.Merger.SpineBack

namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine DCH.Merger DisjointCoreBack SpineBack
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Mem Name)
set_option maxRecDepth 2048

variable {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k workFront workTP : ℕ} {f : Heap} {w : SpineBack.Window}

def PhaseAllowance (a : SpineBackInput d root I K side q L J G flip u u' k workFront workTP p f w)
    (extra : ℕ) :=
  ∀ qs rs H (_ : Joined p qs rs H),
    ∀ {y scale}, Nonempty (SpineFees I J L a.old y workFront workTP (p.units qs rs) scale) →
      Nonempty (SpineFees I J L a.old y workFront (workTP+extra) (p.units qs rs) scale)

theorem PhaseAllowance.ofSlack
    (a : SpineBackInput d root I K side q L J G flip u u' k workFront workTP p f w)
    {extra : ℕ}
    (slack : ∀ qs rs H, Joined p qs rs H → ∀ {y scale}
      (fees : SpineFees I J L a.old y workFront workTP (p.units qs rs) scale),
      extra ≤ (fees.ops.map Prod.fst).sum +
        (fees.prior*units I J L+fees.priorPer*(fees.A.card+fees.B.card)) - (workFront+workTP)) :
    PhaseAllowance a extra := by
  intro qs rs H done y scale fees
  obtain ⟨fees⟩ := fees
  have paid := fees.other
  have more := slack qs rs H done fees
  exact ⟨fees.addPhase (by omega)⟩

/-- Reuse an input whose row correspondence pays for a larger phase.
The extended accounting is passed directly to `SpineBack.backBound`. -/
def withPrepLoad {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩)
    (a : SpineBackInput d root I K side q L J G flip u u' k workFront workTP p f w)
    (paid : PhaseAllowance a (prepWork l r + legacyLoadWork)) :
    SpineBackInput d root I K side q L J G flip u u' k workFront
      (workTP + (prepWork l r + legacyLoadWork)) p f w := by
  refine { a with toCorrespondence := { a.toCorrespondence with rows := ?_ } }
  intro qs rs H done
  obtain ⟨h,y,g,placed,tab,scale,part,repair,placement,mask,slots,origins,hits,balance,
    transfer,routes,locality,fees,renew⟩ := a.rows qs rs H done
  exact ⟨h,y,g,placed,tab,scale,part,repair,placement,mask,slots,origins,hits,balance,
    transfer,routes,locality,paid qs rs H done fees,renew⟩

#print axioms withPrepLoad

end DCH.Unified.Merger.PhysMergerFinal.BackChain
