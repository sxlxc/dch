module

public import DCH.Merger.MixedSlab
public import DCH.Merger.ArchiveLedger
import Mathlib.Tactic

/-! For either choice at each old neighbor, refine the complete Phase-I
working slab. The exact ordinary equality set, all stored forward splitters,
and the old and new vertex potentials are accounted together. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "Prior" => discretize V G
local notation "U" => discretize T G

theorem Sites.phaseOne {a b p q : End} {all : Sites table a b} (s : all.Local p q)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (lp : Choice false all.certs all.equalities l.1 v.old.1 p) (rq : Choice true all.certs all.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (shrunk : upperClosure T⊆upperClosure V)
    (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields all.certs all.equalities) (forwardZone S V G))
    (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (arr : ColumnArray (UpperChain U)) (vArr : ∀ x∈Icc p.point.1 q.point.1, arr.Valid x) (csp : ℕ) (large : 125≤csp) :
    ∃ (start : Updated T U G p) (F : List (SiteBand S T G)) (pass : Pass (sharpWindows S U) s.live start arr F)
      (z : Expenses) (log : List (PhaseEvent S T G)),
      start.current.inversions=(if (arr.vertical p.point.1).2<p.point.2 then 1 else 0) ∧
      SiteBand.Tiling U p.point.1 q.point.1 F ∧ Account (sharpWindows S U) pass z log ∧
      DispatchLog (sharpWindows S U) p.point.1 q.point.1 log ∧ SavedCredit table F z.saved ∧
      (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈F.flatMap SiteBand.handles, e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
      PhaseEvent.selections log⊆siteOrigins F ∧
      (∀ z∈s.live.selected, z∈interior (upperClosure T) → z∈siteOrigins F) ∧
      let new := (all.selected \ s.live.selected)∪siteOrigins F
      let view := arr.splitSites s.live.cuts
      view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
        z.rounds+z.saved+z.visits+z.rayWork+42*F.length+s.before.energy+s.after.energy+(∑ z∈S, (phase S T new z).credit csp) ≤
        SplitArray.potential arr.keys.size+all.energy+36*v.fresh.length+9108+(∑ z∈S, (phase S V all.selected z).credit csp) := by
  have left_ := (edit.old_left_link left).2.2.1
  have right_ := (edit.old_right_link right).2.2.1
  have width : p.point.1<q.point.1 := (lp.bound left_).trans (neg_lt_neg_iff.mp (rq.bound (neg_lt_neg right_)))
  have cuts (h : Shortcut) (mem : h∈G) := (formerCuts h mem).shrink (Subset.rfl : upperClosure S⊆_) shrunk
  have oldSwap : GeneralPosition (V∪S : Finset Point) := by rwa [Finset.union_comm]
  obtain ⟨count,cols⟩ := Sites.choice_size s edit left right lp rq oldSwap oldDis.symm formerCuts shrunk owners owned separate apart spacing
  have ord (v : Point) (mem : v∈upperVertices S) : v∉upperHull T :=
    no_partner_boundary gp (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis (upperVertices_subset _ mem))
  have spans (x : ℝ) (h : x∈Icc p.point.1 q.point.1) : Spans (UpperChain S) x := by
    obtain ⟨⟨l,hl,lo⟩,r,hr,hi⟩ := (domains x h).1
    exact ⟨⟨l,hl,lo.le⟩,r,hr,hi.le⟩
  have model := RoofSite.of_shortcuts cuts (fun x hx => (domains x hx).2) spans (fun v h _ => ord v h)
  obtain ⟨start,F,height,pass,tiles,splitCost⟩ := repair (sharpWindows S U) s.live arr vArr model (clippedRegion_mono shrunk G)
  obtain ⟨z,es,cost,log,pay⟩ := pass.account_with model cuts oldGP oldDis all.selected csp 42 large s.cover
  have marked := cost.kept
  have retain (v : Point) (selected : v∈s.live.selected) (inside : v∈interior (upperClosure T)) : v∈siteOrigins F := by
    have old : v∈siteOrigins s.live.bands := s.live.nonempty_origins width ▸ selected
    have vert := s.live.selected_vertices v selected
    have cap := (clipped_classification cuts vert.1).2.mpr inside
    exact pass.retains model old (model.clipped ▸ cap)
  let new := (all.selected \ s.live.selected)∪siteOrigins F
  have survive (v : Point) (_ : v∈S) (was : v∈all.selected) (inside : v∈interior (upperClosure T)) : v∈new := by
    by_cases mem : v∈s.live.selected
    · exact Finset.mem_union_right _ (retain v mem inside)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨was,mem⟩)
  have actual := pay new (marked.trans Finset.subset_union_right)
  have phases := settle S T V all.selected new csp p.point.1 q.point.1 shrunk survive
  refine ⟨start,F,pass,z,es,height,tiles,cost,log,cost.savedCredit,fun _ h => tiles.exact_equalities model width cuts gp dis domains h,marked,retain,?_⟩
  dsimp only at splitCost ⊢
  have credit := s.account
  change _+(∑ v∈S, (phase S T new v).credit csp) ≤ _
  omega

end DCH.Merger.Historical
