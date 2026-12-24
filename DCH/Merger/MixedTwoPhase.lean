module

public import DCH.Merger.ReestablishPacket
import Mathlib.Tactic

/-! For either choice at each old neighbor, refine the complete Phase-I
working slab. The exact ordinary equality set, all stored forward splitters,
and the old and new vertex potentials are accounted together. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "Prior" => discretize V G
local notation "U" => discretize T G
local notation "D" => discretize S K

def Sites.Repaired {a b p q : End} {all : Sites table a b} (s : all.Local p q)
    (arr : ColumnArray (UpperChain U)) (revArr : ColumnArray (UpperChain T))
    (tab : CandidateTable T) (K : Finset Shortcut) (csp limit : ℕ) : Prop :=
    ∃ (start : Updated T U G p) (F : List (SiteBand S T G)) (pass : Pass (sharpWindows S U) s.live start arr F)
      (z : Expenses) (log : List (PhaseEvent S T G)),
      start.current.inversions=(if (arr.vertical p.point.1).2<p.point.2 then 1 else 0) ∧
      SiteBand.Tiling U p.point.1 q.point.1 F ∧ Account (sharpWindows S U) pass z log ∧
      DispatchLog (sharpWindows S U) p.point.1 q.point.1 log ∧ SavedCredit table F z.saved ∧
      (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈F.flatMap SiteBand.handles, e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
      PhaseEvent.selections log⊆siteOrigins F ∧
      (∀ z∈s.live.selected, z∈interior (upperClosure T) → z∈siteOrigins F) ∧
      let fused := SiteBand.fuse F
      let core := fused.filter (fun b => !b.fringe)
      (fused.filter SiteBand.fringe).length ≤ 2 ∧
      (∀ b ∈ fused, (b.leftCut=true → b.lo=p.point.1) ∧ (b.rightCut=true → b.hi=q.point.1)) ∧
      ∃ (result : List (List (CertifiedPiece S T G K))) (last : ColumnArray (UpperChain T)) (look : ℕ)
        (trace : StoredSecond (sharpWindows T (discretize S K)) tab revArr core last result look) (effort : ℕ),
      core.Forall₂ (fun b ps => CertifiedPiece.Tiles b.lo b.hi ps) result ∧ SecondCosts (sharpWindows T (discretize S K)) trace effort ∧
      let new := (all.selected \ s.live.selected)∪siteOrigins F
      let view := arr.splitSites s.live.cuts
      view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
        z.rounds+z.saved+z.visits+z.rayWork+look+effort+SplitArray.potential last.keys.size+s.before.energy+s.after.energy+3*(∑ z∈S, (phase S T new z).credit csp) ≤
        limit

theorem Sites.twoPhases_at {a b p q : End} {all : Sites table a b} (s : all.Local p q)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (lp : Choice false all.certs all.equalities l.1 v.old.1 p) (rq : Choice true all.certs all.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (shrunk : upperClosure T⊆upperClosure V)
    (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields all.certs all.equalities) (forwardZone S V G))
    (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (arr : ColumnArray (UpperChain U)) (vArr : ∀ x∈Icc p.point.1 q.point.1, arr.Valid x) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (revArr : ColumnArray (UpperChain T)) (vRev : ∀ x∈Icc p.point.1 q.point.1, x∈Icc l.1 r.1 → revArr.Valid x) (tab : CandidateTable T)
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (innerSpaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z) :
    Sites.Repaired s arr revArr tab K csp (SplitArray.potential arr.keys.size+SplitArray.potential revArr.keys.size+all.energy+80*v.fresh.length+9536+3*(∑ z∈S, (phase S V all.selected z).credit csp)) := by
  obtain ⟨start,F,pass,z,log,height,tiles,record,dispatch,saved,eqs,marked,kept,first⟩ :=
    Sites.phaseOne s edit left right lp rq oldGP oldDis gp dis formerCuts shrunk owners owned separate apart spacing domains arr vArr csp large
  have cuts (h : Shortcut) (mem : h∈G) := (formerCuts h mem).shrink (Subset.rfl : upperClosure S⊆_) shrunk
  have revCuts (k : Shortcut) (mem : k∈K) := (oldCuts k mem).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have sp {chain : List Point} {x : ℝ} (h : InnerSpan chain x) : Spans chain x :=
    ⟨let ⟨v,hv,le⟩ := h.1; ⟨v,hv,le.le⟩,let ⟨v,hv,le⟩ := h.2; ⟨v,hv,le.le⟩⟩
  have ord (v : Point) (mem : v∈upperVertices S) : v∉upperHull T :=
    no_partner_boundary gp (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis (upperVertices_subset _ mem))
  have forward := RoofSite.of_shortcuts cuts (fun x h => (domains x h).2) (fun x h => sp (domains x h).1) (fun v h _ => ord v h)
  have swap : GeneralPosition (T∪S : Finset Point) := by rwa [Finset.union_comm]
  have ord' (v : Point) (mem : v∈upperVertices T) : v∉upperHull S :=
    no_partner_boundary swap (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis.symm (upperVertices_subset _ mem))
  have reverse := RoofSite.of_shortcuts revCuts (fun x h => (domains x h).1) (fun x h => sp (domains x h).2) (fun v h _ => ord' v h)
  have clean := SiteBand.fuse_correct tiles forward
  obtain ⟨result,last,look,trace,covered⟩ := complete_at_reverse clean forward reverse cuts revCuts domains (sharpWindows T D) tab revArr (by
    intro e f mem
    have ends := reverse_endpoints clean.tiling edit (Sites.choice_wings s left right lp rq)
      (fun _ h => span_between (endpoint_mem p) (endpoint_mem q) h) left right mem
    obtain ⟨_,lo,lt,hi⟩ := clean.tiling.restrictions _ mem
    exact ⟨vRev _ ⟨lo,lt.le.trans hi⟩ ⟨ends.1,lt.le.trans ends.2⟩,
      vRev _ ⟨lo.trans lt.le,hi⟩ ⟨ends.1.trans lt.le,ends.2⟩⟩)
  let new := (all.selected \ s.live.selected)∪siteOrigins F
  obtain ⟨effort,paid,budget⟩ := second_sublist s.live clean.tiling edit left right (Sites.choice_wings s left right lp rq)
    E Q innerSpaced revApart marks belongs oldGP oldDis forward reverse cuts revCuts oldCuts
    (fun x h => (domains x h).1) all.selected new csp (List.filter_sublist ..) trace
  have count := SiteBand.fuse_length F
  have small : ((SiteBand.fuse F).filter (fun b => !b.fringe)).length ≤ (SiteBand.fuse F).length := List.filter_sublist.length_le
  have oldSwap : GeneralPosition (V∪S : Finset Point) := by rwa [Finset.union_comm]
  obtain ⟨short,_⟩ := Sites.choice_size s edit left right lp rq oldSwap oldDis.symm formerCuts shrunk owners owned separate apart spacing
  have rank := trace.lookup_cost
  have survive (v : Point) (_ : v∈S) (was : v∈all.selected) (inside : v∈interior (upperClosure T)) : v∈new := by
    by_cases mem : v∈s.live.selected
    · exact Finset.mem_union_right _ (kept v mem inside)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨was,mem⟩)
  have phases := settle S T V all.selected new csp p.point.1 q.point.1 shrunk survive
  refine ⟨start,F,pass,z,log,height,tiles,record,dispatch,saved,eqs,marked,kept,clean.fringe_length,clean.ends,result,last,look,trace,effort,covered,paid,?_⟩
  dsimp only at first ⊢
  change _ + 3*(∑ v∈S, (phase S T new v).credit csp) ≤ _
  change _ + (∑ v∈S, (phase S T new v).credit csp) ≤ _ at first
  omega

theorem Sites.twoPhases {a b p q : End} {all : Sites table a b} (s : all.Local p q)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (lp : Choice false all.certs all.equalities l.1 v.old.1 p) (rq : Choice true all.certs all.equalities r.1 v.old.1 q)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (shrunk : upperClosure T⊆upperClosure V)
    (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G) (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (apart : (all.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields all.certs all.equalities) (forwardZone S V G))
    (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (arr : ColumnArray (UpperChain U)) (vArr : ∀ x∈Icc p.point.1 q.point.1, arr.Valid x) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (revArr : ColumnArray (UpperChain T)) (vRev : ∀ x∈Icc p.point.1 q.point.1, revArr.Valid x) (tab : CandidateTable T)
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (innerSpaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z) :
    Sites.Repaired s arr revArr tab K csp (SplitArray.potential arr.keys.size+SplitArray.potential revArr.keys.size+all.energy+80*v.fresh.length+9536+3*(∑ z∈S, (phase S V all.selected z).credit csp)) :=
  Sites.twoPhases_at s edit left right lp rq oldGP oldDis gp dis formerCuts shrunk owners owned separate apart spacing
    domains arr vArr csp large oldCuts revArr (fun x h _ => vRev x h) tab E Q innerSpaced revApart marks belongs

end DCH.Merger.Historical
