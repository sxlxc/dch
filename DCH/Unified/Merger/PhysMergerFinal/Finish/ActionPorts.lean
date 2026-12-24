module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Boundary
open Overlay Historical Exchange Set
open DCH.Merger.Physical.PaperReplace.EqualityIndex
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {z : SiteData} {c : Columns} {tab : CandidateTable V}
  {w : History.Guarded τ S V T H L ss us view l r own}


local notation "prev" => storedRows (UpperChain V) rfl
local notation "Y" => EdgeEquality V S L
local notation "C" => PointCertificate V S L

variable {out : CandidateTable T} {read : GuardAccess} {a b : Option Point}
  {core next : List (HeldSegment S L out)} {n : ℕ}

theorem action (bw : Reflects τ V S L us c)
    (run : BoundaryAction view read w.faces.p.point w.faces.q.point w.pair.back.blocks a b
      core next n) :
    (west w = true → ∃ z, Starts w c z) ∧ (east w = true → ∃ z, Stops w c z) := by
  cases run with
  | closed _ offL offR => simp [west,east,offL,offR]
  | left _ l r m key ran =>
    cases ran with
    | left _ _ _ piece =>
      exact ⟨fun _ => west_open bw m key l piece,by simp [east,r]⟩
  | right _ l r m key ran =>
    cases ran with
    | right _ _ _ piece =>
      exact ⟨by simp [west,l],fun _ => east_open bw m key r piece⟩
  | both _ l r ml mr kl kr one two =>
    cases one with
    | left _ _ _ fst =>
      cases two with
      | right _ _ _ snd =>
        exact ⟨fun _ => west_open bw ml kl l fst,fun _ => east_open bw mr kr r snd⟩
  | joined l r ml mr kl kr ran =>
    cases ran with
    | join _ _ _ _ _ _ fst snd =>
      exact ⟨fun _ => west_open bw ml kl l fst,fun _ => east_open bw mr kr r snd⟩

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
