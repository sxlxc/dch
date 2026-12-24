module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Envelope
public import DCH.Unified.Merger.PhysMergerFinal.Border.Ledger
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

open SplitterFast (fastSplitter)
open FingerTree24Mut (Step)
open Forward (columns)
variable {lo hi : Loc} {g : Heap} {z₀ : SiteData}
  {l d : BoundRec} {vs : List Loc} {handle : Word} {phi : ℕ}


open TwoPhaseEngine.Cursor (Marked Walk along Model Physical)
open Set
variable {u w : Loc} {n : ℕ}
local notation "outer" => UpperChain (discretize T H)
local notation "count" => DCH.Merger.closedColumns

variable {c e : ℝ} {u' w' : Loc}
open DisjointCoreBack DCH.Merger.Physical BridgeCode
variable {I J : Inputs} {b₀ : Bool} {pivot : Point} {L : List Point}
  {old new : Finset Point} {ys : List SiteData} {cost : ℕ}

/-- The physical probes and both guarded walks draw on one column budget. -/
def refineRate := 206 * bufferRate + 64 * Wing.C_clip_step + 1160

theorem rate_bound {A B C F k y n Y t : ℕ}
    (charge : t ≤ A + B*(1+n+y) + C*Y)
    (cost : n ≤ 204 + 2*k) (budget : Y ≤ 64 + k)
    (available : k + y ≤ F) :
    1160+t ≤ A + (206*B + 64*C + 1160)*(1+F) := by
  have b := Nat.mul_le_mul_left B (show 1+n+y ≤ 206*(1+F) by omega)
  have c := Nat.mul_le_mul_left C (show Y ≤ 64*(1+F) by omega)
  rw [←Nat.mul_assoc,mul_comm B 206] at b
  rw [←Nat.mul_assoc,mul_comm C 64] at c
  rw [Nat.add_mul,Nat.add_mul, Nat.mul_add 1160]
  omega

theorem Bill.total (bill : Bill τ j W B cost ys)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (above : Above (discretize T H) j) (frame : j.a.Ordered j.d)
    (legal : LegalReplace I b₀ pivot L) (edit : J = I.replace b₀ pivot L)
    (source : S = (J.side sd).toFinset) (target : T = (J.side (!sd)).toFinset)
    (unused : ∀ z ∈ upperVertices S, z.1 ∈ Ioo j.a.point.1 j.d.point.1 → z ∉ old)
    (saved : RecordsSelections τ ys new)
    (zone : OpeningSpan T H j.a.point.1 j.d.point.1 c e k)
    (bound : B ≤ 204+2*k) :
    ∃ A, consumedOrigins I J L old new sd A ∧
      TreeBill (archiveReserve [j.z]) (archiveReserve ys) (1160+cost)
        (refineRate * (1+(k+(A.card+L.length)))) ∧
      ys.length ≤ 1 + (A.card + L.length) := by
  obtain ⟨A,charged,pay,size_⟩ := bill.ledger model above frame legal edit source target unused saved
  refine ⟨A,charged,?_,size_⟩
  unfold TreeBill at pay ⊢
  rw [←Nat.add_assoc] at pay
  rw [Nat.add_assoc 1160]
  exact rate_bound pay bound zone.charge le_rfl

end DCH.Unified.Merger.PhysMergerFinal.Border
