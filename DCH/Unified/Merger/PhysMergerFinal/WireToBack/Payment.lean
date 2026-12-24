module
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.Routing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.WireToBack
open DCH.Merger DisjointCoreBack SpineBack BackChain
open BackPrep (loadBackBanksCost)
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Mem Name)
open GuardWindowBridge.Schedule (Event)

def wirePrepLoadBound (events : ℕ) (p : Plan) :=
  88*events + 179 + loadBackBanksCost + 32*(p.left.w.size+p.right.w.size) +
    5*(p.left.old.length+p.right.old.length)

theorem wirePrepLoad_linear {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) (es : List Event) {p : Plan}
    (left : l.plan = p.left) (right : r.plan = p.right) :
    wireCost es + routeCost + prepWork l r + loadWork ≤ wirePrepLoadBound es.length p := by
  have bound := prepLoad_linear l r
  rw [left,right] at bound
  rw [routeCost_eq]
  unfold wireCost wirePrepLoadBound
  omega

def legacyWirePrepLoadBound (events : ℕ) (p : Plan) :=
  88*events + 179 + BackPrep.Legacy.loadBackBanksCost + 32*(p.left.w.size+p.right.w.size) +
    5*(p.left.old.length+p.right.old.length)

theorem legacyWirePrepLoad_linear {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) (es : List Event) {p : Plan}
    (left : l.plan = p.left) (right : r.plan = p.right) :
    wireCost es + routeCost + prepWork l r + legacyLoadWork ≤ legacyWirePrepLoadBound es.length p := by
  have bound := legacyPrepLoad_linear l r
  rw [left,right] at bound
  rw [routeCost_eq]
  unfold wireCost legacyWirePrepLoadBound
  omega

variable {d : Directory} {root : ℕ} {I J : Inputs} {K G : Finset Point}
  {side flip : Bool} {q : Point} {L : List Point} {u u' : Name} {p : Plan}
  {k workFront workTP : ℕ} {f : Heap} {w : SpineBack.Window}

def WirePrepLoadAllowance
    (a : SpineBackInput d root I K side q L J G flip u u' k workFront workTP p f w) : Prop :=
  ∀ qs rs H, Joined p qs rs H → ∀ {y scale}
    (fees : SpineFees I J L a.old y workFront workTP (p.units qs rs) scale),
    legacyWirePrepLoadBound (2*L.length+12) p ≤ (fees.ops.map Prod.fst).sum +
      (fees.prior*units I J L+fees.priorPer*(fees.A.card+fees.B.card)) - (workFront+workTP)

/-- Charge the wire pass, copies, and both preparation stages using the
existing phase fee allowance. The slack may use the geometry's event cap. -/
def withWirePrepLoad {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) {es : List Event} (events : p.events = es)
    (left : l.plan = p.left) (right : r.plan = p.right)
    (a : SpineBackInput d root I K side q L J G flip u u' k workFront workTP p f w)
    (slack : WirePrepLoadAllowance a) :
    SpineBackInput d root I K side q L J G flip u u' k workFront
      (workTP + (wireCost es + routeCost + prepWork l r + legacyLoadWork)) p f w := by
  have count := schedule_bound a.edit a.events
  rw [events] at count
  have bound := (legacyWirePrepLoad_linear l r es left right).trans
    (show legacyWirePrepLoadBound es.length p ≤ legacyWirePrepLoadBound (2*L.length+12) p by
      unfold legacyWirePrepLoadBound
      omega)
  have paid : PhaseAllowance a (wireCost es + routeCost + prepWork l r + legacyLoadWork) :=
    PhaseAllowance.ofSlack a fun qs rs H done {_ _} fees => bound.trans (slack qs rs H done fees)
  refine { a with toCorrespondence := { a.toCorrespondence with rows := ?_ } }
  intro qs rs H done
  obtain ⟨h,y,g,placed,tab,scale,part,repair,placement,mask,slots,origins,hits,balance,
    transfer,routes,locality,fees,renew⟩ := a.rows qs rs H done
  exact ⟨h,y,g,placed,tab,scale,part,repair,placement,mask,slots,origins,hits,balance,
    transfer,routes,locality,paid qs rs H done fees,renew⟩

end DCH.Unified.Merger.PhysMergerFinal.WireToBack
