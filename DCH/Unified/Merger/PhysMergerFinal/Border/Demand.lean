module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Rate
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

def demand (base : Heap) (x : Data) (sd : Bool) (S : Finset Point) :=
  let m := 1+(x.lane sd).length + 2*(2*S.card+1)
  peak base m + 10*(2*S.card+1) + 10 + 2*(x.lane (!sd)).length

theorem demand_bound (a : Pending x sd τ j) (lo hi : Loc) :
    need base j (columns (x.lane (!sd)) τ lo hi).length ≤ demand base x sd S := by
  have size : (pendingVertices S j.a.point.1 j.d.point.1).card ≤ S.card :=
    Finset.card_le_card fun _ m =>
      upperVertices_subset _ (mem_vertexFinset.mp (Finset.mem_filter.mp m).1)
  have probe : probes [j] ≤ 2*S.card+1 := by
    simp only [probes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,
      Refine.Job.budget,probeBudget]
    omega
  have occ : occupancy [j] [] ≤ 1+(x.lane sd).length + 2*(2*S.card+1) := by
    simp only [occupancy,DisjointCore.slots,List.map_cons,List.map_nil,List.append_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,List.length_cons,List.length_nil]
    have := a.lane.length_le
    omega
  have rows : (columns (x.lane (!sd)) τ lo hi).length ≤ (x.lane (!sd)).length :=
    List.length_filter_le _ _
  unfold need demand peak
  dsimp only
  gcongr

end DCH.Unified.Merger.PhysMergerFinal.Border
