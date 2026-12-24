module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Charge
public import DCH.Unified.Merger.TwoPhaseEngine.ForestLedger
public import DCH.Unified.Merger.TwoPhaseEngine.EngineCounts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}


open Start
open MergerCharges CertRefine
variable {x : Data} {sd : Bool} {h base : Heap} {loc : Point → Loc}
  {v t : State} {m B limit k : ℕ} {a b : Contact.Bank} {z : Forward.Aux} {r : Forward.Scratch}

open DisjointCoreBack DCH.Merger.Physical BridgeCode
variable {I J : Inputs} {d dir : Bool} {pivot : Point} {L : List Point}
  {old new : Finset Point} {ys : List SiteData} {cost : ℕ}

theorem Bill.ledger (bill : Bill τ j W B cost ys)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (above : Above (discretize T H) j) (frame : j.a.Ordered j.d)
    (legal : LegalReplace I d pivot L) (edit : J = I.replace d pivot L)
    (source : S = (J.side dir).toFinset) (target : T = (J.side (!dir)).toFinset)
    (unused : ∀ z ∈ upperVertices S, z.1 ∈ Set.Ioo j.a.point.1 j.d.point.1 → z ∉ old)
    (saved : RecordsSelections τ ys new) :
    ∃ A, consumedOrigins I J L old new dir A ∧
      TreeBill (archiveReserve [j.z]) (archiveReserve ys) cost
        (bufferRate * (1+B+(A.card+L.length)) +
          Wing.C_clip_step * allowance (UpperChain (discretize T H)) j) ∧
      ys.length ≤ 1 + (A.card + L.length) := by
  obtain ⟨rows,es,perm,forest,pay⟩ := bill.charged model above frame
  have keep : RecordsSelections τ rows new := fun w m => saved w (perm.mem_iff.mp m)
  obtain ⟨charge,bound⟩ := forest.ledger (by simp [Refine.Separated]) legal edit source target
    (by intro u m;rw [List.mem_singleton.mp m];exact unused) keep
  have count := forest.count
  rw [perm.length_eq,List.length_singleton] at count
  refine ⟨_,charge,?_,count.trans_le (Nat.add_le_add_left bound _)⟩
  exact le_trans pay (Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left bound _)) _) _)

end DCH.Unified.Merger.PhysMergerFinal.Border
