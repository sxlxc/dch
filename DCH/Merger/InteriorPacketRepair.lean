module

public import DCH.Merger.SpliceSecondPaid
public import DCH.Merger.SpliceExtendedColumns
import Mathlib.Tactic

/-! Assemble old-site initialization and the two actual refinements on
the original hulls and their shortcut families. The ordinary guarded
working-slab theorem uses no supplied list of new equalities or new sites. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay TreeSplitter

variable {S T V : Finset Point} {G H K : Finset Shortcut}
local notation "U" => discretize T G
local notation "D" => discretize S K
local notation "Old" => SiteEnd S V G

theorem packet_repair {table : CandidateTable S} {p q : Old} (sites : Sites table p q)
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
    (F : Finset Point) (outerSpacing : SpliceView.SpacedOn V G F (forwardZone S V G)) (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G)
    (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (spanEdit : l.1≤q.point.1 ∧ p.point.1≤r.1)
    (leftP : ∃ z∈F, z.1≤p.point.1) (rightL : ∃ z∈F, l.1≤z.1) (leftR : ∃ z∈F, z.1≤r.1) (rightQ : ∃ z∈F, q.point.1≤z.1) :
    ∃ (a : Updated T U G p) (found : List (SiteBand S T G)) (certs : List (List (CertifiedPiece S T G K)))
      (last : ColumnArray (UpperChain T)) (lookup : ℕ),
      ∃ pass : Pass (sharpWindows S U) sites a arr found,
      (∀ z : Point, z.1 ∈ Icc p.point.1 q.point.1 →
        ((∃ e ∈ found.flatMap SiteBand.handles, e.point=z) ↔ z ∈ upperHull S ∧ z ∈ upperHull T)) ∧
      ∃ second : StoredSecond (sharpWindows T D) records reverseArr (SiteBand.fuse found) last certs lookup,
      lookup+SplitArray.potential last.keys.size ≤ SplitArray.potential reverseArr.keys.size+23*(SiteBand.fuse found).length ∧
      CertifiedPiece.Tiles p.point.1 q.point.1 certs.flatten ∧
      (∀ z∈certs.flatten, Nonempty (z.Archived table records)) ∧
      (∃ (start finish : SiteEnd S T G) (next : Sites table start finish),
        start.point.1=p.point.1 ∧ finish.point.1=q.point.1 ∧ next.bands=SiteBand.fuse found) ∧
      ∃ (z : Expenses) (es : List (PhaseEvent S T G)), Account (sharpWindows S U) pass z es ∧
        DispatchLog (sharpWindows S U) p.point.1 q.point.1 es ∧
        ∀ new : Finset Point, PhaseEvent.selections es ⊆ new → (∀ v∈S, v∈old → v∈interior (upperClosure T) → v∈new) →
        ∃ secondWork, SecondCosts (sharpWindows T D) second secondWork ∧
        let view := arr.splitSites sites.cuts
        view.work+(view.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
          lookup+SplitArray.potential last.keys.size+secondWork+z.rounds+z.saved+z.visits+z.rayWork+3*(∑ v∈S, (phase S T new v).credit csp) ≤
          SplitArray.potential arr.keys.size+SplitArray.potential reverseArr.keys.size+sites.energy+
          80*v.fresh.length+308+377*sites.cuts.length+
          30*(SpliceView.markerCount F p.point.1 l.1+SpliceView.markerCount F r.1 q.point.1)+3*∑ v∈S, (phase S V old v).credit csp := by
  obtain ⟨a,found,certs,last,lookup,pass,exactEq,rev,cost,tiling,archives,
    ⟨start,finish,next,starts,ends,represents⟩,ranks⟩ := repair_both sites gp dis cuts reverseCuts
    shrinking domains guards width arr reverseArr records valid vRev
  have tile := next.tiling
  rw [starts,ends,represents] at tile
  have sp {L : List Point} {x : ℝ} (h : InnerSpan L x) : Spans L x :=
    ⟨let ⟨p,hp,le⟩ := h.1; ⟨p,hp,le.le⟩,let ⟨p,hp,le⟩ := h.2; ⟨p,hp,le.le⟩⟩
  have ord (v : Point) (mem : v∈upperVertices S) : v∉upperHull T :=
    no_partner_boundary gp (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis (upperVertices_subset _ mem))
  have model := RoofSite.of_shortcuts cuts (fun x h => (domains x h).2) (fun x h => sp (domains x h).1) (fun v h _ => ord v h)
  have swap : GeneralPosition (T∪S : Finset Point) := by rwa [Finset.union_comm]
  have ord' (v : Point) (mem : v∈upperVertices T) : v∉upperHull S :=
    no_partner_boundary swap (upperVertices_subset _ mem) (Finset.disjoint_left.mp dis.symm (upperVertices_subset _ mem))
  have mirror := RoofSite.of_shortcuts reverseCuts (fun x h => (domains x h).1) (fun x h => sp (domains x h).2) (fun v h _ => ord' v h)
  obtain ⟨z,es,paid,log,bound⟩ := pass.account_with model cuts oldGP oldDis old csp 42 large covers
  refine ⟨a,found,certs,last,lookup,pass,exactEq,rev,cost,tiling,archives,⟨_,_,next,starts,ends,represents⟩,z,es,paid,log,?_⟩
  intro new keep survive
  obtain ⟨effort,done,completion⟩ := second_packet sites tile edit left right wings E Q spacing apart marks belongs oldGP oldDis
    model mirror cuts reverseCuts oldCuts (fun x h => (domains x h).1) old new csp rev
  have first := bound new keep
  have drop := settle S T V old new csp p.point.1 q.point.1 shrunk survive
  have count := SiteBand.fuse_length found
  have columns := SpliceView.extended_columns_on edit owners owned shrunk separate outerSpacing
    (p:=p.point) (q:=q.point) left right
    (fun x hx => wings x ⟨hx.1,hx.2.trans_le spanEdit.1⟩ (.inl ⟨l,left,hx.2⟩))
    (fun x hx => wings x ⟨spanEdit.2.trans_lt hx.1,hx.2⟩ (.inr ⟨r,right,hx.1⟩)) leftP rightL leftR rightQ
  refine ⟨effort,done,?_⟩
  dsimp only at ranks ⊢
  omega

end DCH.Merger.Historical
