module

public import DCH.Merger.IndexedSiteBudget
import Mathlib.Tactic

/-! Assemble old-site initialization and the two actual refinements on
the original hulls and their shortcut families. The ordinary guarded
working-slab theorem uses no supplied list of new equalities or new sites. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
namespace GuardIndex
variable {S V : Finset Point} {G : Finset Shortcut}

theorem owner_before (d : Bool) (p : SiteEnd S V G) : key d p.point.1≤key d (face d p).1 := by
  cases p with
  | selected c => exact (at_origin d c).2
  | equality e => rw [equality_face]; rfl

theorem brackets {A : Finset (PointCertificate S V G)} {X : Finset (EdgeEquality S V G)} {p : SiteEnd S V G}
    (mem : p∈ends A X) :
    (∃ z∈fields A X, z.1≤p.point.1) ∧ ∃ z∈fields A X, p.point.1≤z.1 := by
  cases p with
  | selected c =>
    have a := selected_mem mem
    exact ⟨⟨c.left,Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ a)),c.origin_mem.1⟩,
      ⟨c.right,Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ a)),c.origin_mem.2⟩⟩
  | equality e =>
    have m : e∈X := by simpa [ends] using mem
    have hit : e.point∈fields A X := Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)
    exact ⟨⟨_,hit,le_rfl⟩,⟨_,hit,le_rfl⟩⟩

end GuardIndex

namespace Historical
open Set Overlay TreeSplitter

variable {S T V : Finset Point} {G H K : Finset Shortcut}
local notation "U" => discretize T G
local notation "D" => discretize S K
local notation "Old" => SiteEnd S V G

theorem indexed_packet_repair {table : CandidateTable S} {p q : Old} (sites : Sites table p q)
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
          80*v.fresh.length+9536+3*∑ v∈S, (phase S V old v).credit csp := by
  let F := GuardIndex.fields A X
  have ⟨leftP,_⟩ := GuardIndex.brackets nearLeft.1
  have ⟨_,rightQ⟩ := GuardIndex.brackets nearRight.1
  have le : p.point.1≤l.1 := (GuardIndex.owner_before false p).trans nearLeft.2.1
  have ge : r.1≤q.point.1 := by
    have h := (GuardIndex.owner_before true q).trans nearRight.2.1
    simpa [GuardIndex.key] using h
  have lr : l.1<r.1 := (edit.old_left_link left).2.2.1.trans (edit.old_right_link right).2.2.1
  have rightL : ∃ z∈F, l.1≤z.1 := let ⟨z,mem,above⟩ := rightQ; ⟨z,mem,lr.le.trans (ge.trans above)⟩
  have leftR : ∃ z∈F, z.1≤r.1 := let ⟨z,mem,below⟩ := leftP; ⟨z,mem,below.trans (le.trans lr.le)⟩
  have lm : SpliceView.markerCount F p.point.1 l.1≤3 := GuardIndex.nearest_three false nearLeft innerApart
  have rm : SpliceView.markerCount F r.1 q.point.1≤3 := by
    have g := GuardIndex.nearest_three true nearRight innerApart
    let Xr := F.filter (fun z => GuardIndex.key true z.1∈Ioo (GuardIndex.key true q.point.1) (GuardIndex.key true r.1))
    have eq : Xr=F.filter (fun z => z.1∈Ioo r.1 q.point.1) := by ext z; simp [Xr,GuardIndex.key,and_comm]
    change Xr.card≤3 at g
    rwa [eq] at g
  have oldSwap : GeneralPosition (V∪S : Finset Point) := by rwa [Finset.union_comm]
  have total := sites.twenty_four edit left right A X indexed (.inl nearLeft) (.inl nearRight) formerCuts oldSwap oldDis.symm separate innerApart
  have lr := (edit.old_left_link left).2.2.1.trans (edit.old_right_link right).2.2.1
  have lo : p.point.1≤l.1 := (GuardIndex.owner_before false p).trans nearLeft.2.1
  have hi : r.1≤q.point.1 := neg_le_neg_iff.mp ((GuardIndex.owner_before true q).trans nearRight.2.1)
  obtain ⟨a,found,certs,last,lookup,pass,eqs,second,cost,tile,archive,next,z,es,account,log,all⟩ := packet_repair
    sites gp dis cuts reverseCuts shrinking domains guards width arr reverseArr records valid vRev oldGP oldDis old csp large covers
    shrunk edit left right wings E Q spacing apart marks belongs oldCuts F outerSpacing owners owned separate ⟨lr.le.trans hi,lo.trans lr.le⟩ leftP rightL leftR rightQ
  refine ⟨a,found,certs,last,lookup,pass,eqs,second,cost,tile,archive,next,z,es,account,log,?_⟩
  intro new keep survive
  obtain ⟨effort,done,bound⟩ := all new keep survive
  exact ⟨effort,done,by dsimp only at bound ⊢; omega⟩

end Historical
end DCH.Merger
