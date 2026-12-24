module

public import DCH.Merger.RepairOutputBudget
public import DCH.Merger.SpliceSlabBudget
import Mathlib.Tactic

/-! Charge all inter-site rank searches in the restored repair to the
actual first-phase output events and old input vertex phases. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter
variable {S T V : Finset Point} {H K G : Finset Shortcut}
local notation "U" => discretize T H
local notation "D" => discretize S K
local notation "Prior" => SiteEnd S V G

theorem restored_repair_output_paid {p q : Prior} (sites : StoredSites p q)
    (inner : CandidateTable S) (prior : sites.Framed inner)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (reverseCuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (shrinking : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) G)
    (domains : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (guards : roof (UpperChain S) p.point.1 ≤ cap T H p.point.1 ∧ roof (UpperChain S) q.point.1 ≤ cap T H q.point.1)
    (width : p.point.1 < q.point.1)
    (arr : ColumnArray (UpperChain U)) (reverseArr : ColumnArray (UpperChain T)) (records : CandidateTable T)
    (valid : ∀ x ∈ Icc p.point.1 q.point.1, arr.Valid x) (vRev : ∀ x ∈ Icc p.point.1 q.point.1, reverseArr.Valid x)
    (old : Finset Point) (csp : ℕ) (large : 87≤csp) (shrunk : upperClosure T⊆upperClosure V)
    (past : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈interior (upperClosure V))
    (covers : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∈old → v.1∈sites.cuts) :
    ∃ (a : Updated T U H p) (found : List (SiteBand S T H)) (certs : List (List (CertifiedPiece S T H K)))
      (last : ColumnArray (UpperChain T)) (lookup : ℕ),
      ∃ pass : StoredDispatch (sharpWindows S U) sites a arr found,
      (∀ z : Point, z.1 ∈ Icc p.point.1 q.point.1 →
        ((∃ e ∈ found.flatMap SiteBand.handles, e.point=z) ↔ z ∈ upperHull S ∧ z ∈ upperHull T)) ∧
      StoredSecond (sharpWindows T D) records reverseArr (SiteBand.fuse found) last certs lookup ∧
      lookup+SplitArray.potential last.keys.size ≤ SplitArray.potential reverseArr.keys.size+23*(SiteBand.fuse found).length ∧
      (∀ z∈certs.flatten, Nonempty (z.Archived inner records)) ∧
      CertifiedPiece.Tiles p.point.1 q.point.1 certs.flatten ∧
      ∃ (charges : Expenses) (es : List (PhaseEvent S T H)), DispatchExpenses (sharpWindows S U) pass charges ∧
        DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧ (es.map (PhaseEvent.work (sharpWindows S U))).sum=charges.rayWork ∧
        ∀ new : Finset Point, PhaseEvent.selections es ⊆ new → (∀ v∈S, v∈old → v∈interior (upperClosure T) → v∈new) →
        let z := arr.splitSites sites.cuts
        z.work+(z.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential z.last.keys.size+
          lookup+SplitArray.potential last.keys.size+charges.rounds+charges.saved+charges.visits+charges.rayWork+(∑ v∈S, (phase S T new v).credit csp) ≤
          SplitArray.potential arr.keys.size+SplitArray.potential reverseArr.keys.size+sites.energy+
          6*openColumns (UpperChain U) p.point.1 q.point.1+411*sites.cuts.length+
          ∑ v∈S, (phase S V old v).credit csp := by
  obtain ⟨a,found,certs,last,lookup,pass,eqs,second,cost,archive,tile,init⟩ := restored_repair sites inner prior gp dis cuts
    reverseCuts shrinking domains guards width arr reverseArr records valid vRev
  have sp {L : List Point} {x : ℝ} (h : InnerSpan L x) : Spans L x :=
    ⟨let ⟨p,hp,le⟩ := h.1; ⟨p,hp,le.le⟩,let ⟨p,hp,le⟩ := h.2; ⟨p,hp,le.le⟩⟩
  have ord (v : Point) (mem : v∈upperVertices S) : v∉upperHull T :=
    no_partner_boundary gp (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis (upperVertices_subset _ mem))
  have model := RoofSite.of_shortcuts cuts (fun x h => (domains x h).2) (fun x h => sp (domains x h).1) (fun v h _ => ord v h)
  obtain ⟨z,es,paid,log,rays,bound⟩ := dispatch_output_payment pass model cuts old csp large shrunk past covers
  refine ⟨a,found,certs,last,lookup,pass,eqs,second,cost,archive,tile,z,es,paid,log,rays,?_⟩
  intro new keep survive
  have := bound new keep survive
  dsimp only at init ⊢
  omega

end DCH.Merger
