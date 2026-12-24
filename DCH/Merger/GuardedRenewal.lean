module

public import DCH.Merger.SelectionRetention
import Mathlib.Tactic

/-! A guarded replacement pays both refinements with the selected set
actually stored by its returned history. The phase budget applies to
this concrete output without parameters for newly selected pivots. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter
variable {S V T : Finset Point} {G K : Finset Shortcut}
local notation "U" => discretize T G
local notation "D" => discretize S K
local notation "Old" => SiteEnd S V G

theorem Sites.selected_vertices {table : CandidateTable S} {p q : Old} (s : Sites table p q) (v : Point) (mem : v∈s.selected) :
    v∈upperVertices S := by
  induction s with
  | done => exact at_vertex mem
  | step c tail ih => exact (Finset.mem_union.mp mem).elim at_vertex ih

theorem renew_indexed_packet {table : CandidateTable S} {p q : Old} (sites : Sites table p q)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h ∈ G, h.Local (upperClosure S) (upperClosure T)) (reverseCuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (shrinking : clippedRegion (upperClosure T) G ⊆ clippedRegion (upperClosure V) G)
    (domains : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (guards : roof (UpperChain S) p.point.1 ≤ cap T G p.point.1 ∧ roof (UpperChain S) q.point.1 ≤ cap T G q.point.1)
    (width : p.point.1 < q.point.1)
    (arr : ColumnArray (UpperChain U)) (reverseArr : ColumnArray (UpperChain T)) (records : CandidateTable T)
    (valid : ∀ x ∈ Icc p.point.1 q.point.1, arr.Valid x) (vRev : ∀ x ∈ Icc p.point.1 q.point.1, reverseArr.Valid x)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (old : Finset Point) (csp : ℕ) (large : 125≤csp) (covers : sites.Covers old) (shrunk : upperClosure T⊆upperClosure V)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (wings : Wings v S V G p.point.1 q.point.1)
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (spacing : SpliceView.SpacedOn S K E (reverseZone S V G))
    (apart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (A : Finset (PointCertificate S V G)) (X : Finset (EdgeEquality S V G))
    (indexed : ∀ z∈sites.records, z∈GuardIndex.ends A X)
    (nearLeft : GuardIndex.Nearest false A X p l.1) (nearRight : GuardIndex.Nearest true A X q r.1)
    (innerApart : (A : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V))
    (outerSpacing : SpliceView.SpacedOn V G (GuardIndex.fields A X) (forwardZone S V G)) (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G)
    (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V))) :
    ∃ (a : Updated T U G p) (found : List (SiteBand S T G)) (certs : List (List (CertifiedPiece S T G K)))
      (last : ColumnArray (UpperChain T)) (lookup : ℕ),
      ∃ pass : Pass (sharpWindows S U) sites a arr found,
      (∀ z : Point, z.1 ∈ Icc p.point.1 q.point.1 →
        ((∃ e ∈ found.flatMap SiteBand.handles, e.point=z) ↔ z ∈ upperHull S ∧ z ∈ upperHull T)) ∧
      ∃ second : StoredSecond (sharpWindows T D) records reverseArr (SiteBand.fuse found) last certs lookup,
      lookup+SplitArray.potential last.keys.size ≤ SplitArray.potential reverseArr.keys.size+23*(SiteBand.fuse found).length ∧
      CertifiedPiece.Tiles p.point.1 q.point.1 certs.flatten ∧
      (∀ z∈certs.flatten, Nonempty (z.Archived table records)) ∧
      ∃ (start finish : SiteEnd S T G) (next : Sites table start finish),
        start.point.1=p.point.1 ∧ finish.point.1=q.point.1 ∧ next.bands=SiteBand.fuse found ∧
      ∃ (z : Expenses) (es : List (PhaseEvent S T G)), Account (sharpWindows S U) pass z es ∧
        DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
        let new := (old \ sites.selected) ∪ next.selected
        PhaseEvent.selections es⊆next.selected ∧
        (∀ v∈sites.selected, v∈interior (upperClosure T) → v∈next.selected) ∧
        ∃ secondWork, SecondCosts (sharpWindows T D) second secondWork ∧
        let view := arr.splitSites sites.cuts
        view.work+(view.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
          lookup+SplitArray.potential last.keys.size+secondWork+z.rounds+z.saved+z.visits+z.rayWork+3*(∑ v∈S, (phase S T new v).credit csp) ≤
          SplitArray.potential arr.keys.size+SplitArray.potential reverseArr.keys.size+sites.energy+
          80*v.fresh.length+9536+3*∑ v∈S, (phase S V old v).credit csp := by
  obtain ⟨a,found,certs,last,lookup,pass,eqs,second,cost,tile,archive,⟨start,finish,next,hs,hf,repr⟩,z,es,account,log,all⟩ :=
    indexed_packet_repair sites gp dis cuts reverseCuts shrinking domains guards width arr reverseArr records valid vRev oldGP oldDis
      old csp large covers shrunk edit left right wings E Q spacing apart marks belongs oldCuts A X indexed nearLeft nearRight innerApart
      formerCuts outerSpacing owners owned separate
  have nextWidth : start.point.1<finish.point.1 := hs ▸ hf ▸ width
  have newOrigins : siteOrigins found=next.selected := by rw [←fuse_origins,←repr,next.nonempty_origins nextWidth]
  have keep : PhaseEvent.selections es⊆next.selected := newOrigins ▸ account.kept
  have sp {L : List Point} {x : ℝ} (h : InnerSpan L x) : Spans L x :=
    ⟨let ⟨p,hp,le⟩ := h.1; ⟨p,hp,le.le⟩,let ⟨p,hp,le⟩ := h.2; ⟨p,hp,le.le⟩⟩
  have ord (v : Point) (mem : v∈upperVertices S) : v∉upperHull T :=
    no_partner_boundary gp (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis (upperVertices_subset _ mem))
  have model := RoofSite.of_shortcuts cuts (fun x h => (domains x h).2) (fun x h => sp (domains x h).1) (fun v h _ => ord v h)
  have retain (v : Point) (selected : v∈sites.selected) (inside : v∈interior (upperClosure T)) : v∈next.selected := by
    have vert := sites.selected_vertices v selected
    have oldBand : v∈siteOrigins sites.bands := sites.nonempty_origins width ▸ selected
    have cap := (clipped_classification cuts vert.1).2.mpr inside
    rw [←model.clipped] at cap
    exact newOrigins ▸ pass.retains model oldBand cap
  let new := (old \ sites.selected) ∪ next.selected
  have kept : PhaseEvent.selections es⊆new := keep.trans Finset.subset_union_right
  have stable (v : Point) (_ : v∈S) (was : v∈old) (inside : v∈interior (upperClosure T)) : v∈new := by
    by_cases mem : v∈sites.selected
    · exact Finset.mem_union_right _ (retain v mem inside)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨was,mem⟩)
  obtain ⟨effort,done,bound⟩ := all new kept stable
  exact ⟨a,found,certs,last,lookup,pass,eqs,second,cost,tile,archive,start,finish,next,hs,hf,repr,z,es,account,log,keep,retain,effort,done,bound⟩

end DCH.Merger.Historical
