module

public import DCH.Merger.HistoricalExpenses
import Mathlib.Tactic

/-! Assemble old-site initialization and the two actual refinements on
the original hulls and their shortcut families. The ordinary guarded
working-slab theorem uses no supplied list of new equalities or new sites. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter

variable {S T V : Finset Point} {G H K : Finset Shortcut}
local notation "U" => discretize T H
local notation "D" => discretize S K
local notation "Old" => SiteEnd S V G

theorem repair_charged {table : CandidateTable S} {p q : Old} (sites : Sites table p q)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (reverseCuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (shrinking : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) G)
    (domains : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (guards : roof (UpperChain S) p.point.1 ≤ cap T H p.point.1 ∧ roof (UpperChain S) q.point.1 ≤ cap T H q.point.1)
    (width : p.point.1 < q.point.1)
    (arr : ColumnArray (UpperChain U)) (reverseArr : ColumnArray (UpperChain T)) (records : CandidateTable T)
    (valid : ∀ x ∈ Icc p.point.1 q.point.1, arr.Valid x) (vRev : ∀ x ∈ Icc p.point.1 q.point.1, reverseArr.Valid x)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (old : Finset Point) (csp : ℕ) (large : 87≤csp) (covers : sites.Covers old) (shrunk : upperClosure T⊆upperClosure V) :
    ∃ (a : Updated T U H p) (found : List (SiteBand S T H)) (certs : List (List (CertifiedPiece S T H K)))
      (last : ColumnArray (UpperChain T)) (lookup : ℕ),
      ∃ pass : Pass (sharpWindows S U) sites a arr found,
      (∀ z : Point, z.1 ∈ Icc p.point.1 q.point.1 →
        ((∃ e ∈ found.flatMap SiteBand.handles, e.point=z) ↔ z ∈ upperHull S ∧ z ∈ upperHull T)) ∧
      StoredSecond (sharpWindows T D) records reverseArr (SiteBand.fuse found) last certs lookup ∧
      lookup+SplitArray.potential last.keys.size ≤ SplitArray.potential reverseArr.keys.size+23*(SiteBand.fuse found).length ∧
      CertifiedPiece.Tiles p.point.1 q.point.1 certs.flatten ∧
      (∀ z∈certs.flatten, Nonempty (z.Archived table records)) ∧
      (∃ (start finish : SiteEnd S T H) (next : Sites table start finish),
        start.point.1=p.point.1 ∧ finish.point.1=q.point.1 ∧ next.bands=SiteBand.fuse found) ∧
      ∃ (z : Expenses) (es : List (PhaseEvent S T H)), Account (sharpWindows S U) pass z es ∧
        DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
        ∀ new : Finset Point, PhaseEvent.selections es ⊆ new → (∀ v∈S, v∈old → v∈interior (upperClosure T) → v∈new) →
        let view := arr.splitSites sites.cuts
        view.work+(view.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
          lookup+SplitArray.potential last.keys.size+z.rounds+z.saved+z.visits+z.rayWork+(∑ v∈S, (phase S T new v).credit csp) ≤
          SplitArray.potential arr.keys.size+SplitArray.potential reverseArr.keys.size+sites.energy+
          6*openColumns (UpperChain U) p.point.1 q.point.1+251*sites.cuts.length+∑ v∈S, (phase S V old v).credit csp := by
  obtain ⟨a,found,certs,last,lookup,pass,exactEq,rev,cost,tiling,archives,next,ranks⟩ := repair_both sites gp dis cuts reverseCuts
    shrinking domains guards width arr reverseArr records valid vRev
  have sp {L : List Point} {x : ℝ} (h : InnerSpan L x) : Spans L x :=
    ⟨let ⟨p,hp,le⟩ := h.1; ⟨p,hp,le.le⟩,let ⟨p,hp,le⟩ := h.2; ⟨p,hp,le.le⟩⟩
  have ord (v : Point) (mem : v∈upperVertices S) : v∉upperHull T :=
    no_partner_boundary gp (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis (upperVertices_subset _ mem))
  have model := RoofSite.of_shortcuts cuts (fun x h => (domains x h).2) (fun x h => sp (domains x h).1) (fun v h _ => ord v h)
  obtain ⟨z,es,paid,log,bound⟩ := pass.account model cuts oldGP oldDis old csp large covers
  refine ⟨a,found,certs,last,lookup,pass,exactEq,rev,cost,tiling,archives,next,z,es,paid,log,?_⟩
  intro new keep survive
  have localBound := bound new keep
  have drop := settle S T V old new csp p.point.1 q.point.1 shrunk survive
  have count := SiteBand.fuse_length found
  dsimp only at ranks ⊢
  omega

end DCH.Merger.Historical
