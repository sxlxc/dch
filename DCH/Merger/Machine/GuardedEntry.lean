module

public import DCH.Merger.Machine.GuardPair
public import DCH.Merger.RetainedArchive
import Mathlib.Tactic

/-! Starting with a single old certificate thread, run both native
directional locators and apply the two-phase repair to precisely the records
between the two returned pointers. The resulting archived splitter states
carry exactly the potentials paid in this call. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.GuardSeek
open PointerMachine FingerTree.Code FingerTree.Code.Flow Set Overlay GuardIndex Historical TreeSplitter
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "R" => Row S V G
local notation "U" => discretize T G
local notation "D" => discretize S K

theorem repair {a b : End} (archive : Sites table a b) (loc : End→ℕ) (xs ys : List R) (m : Memory)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (srcL : Thread m.heap false loc xs) (srcR : Thread m.heap true loc ys) (argL : m.regs 0=head xs) (argR : m.regs 6=head ys)
    (idxL : Indexed false archive.certs archive.equalities xs l.1) (idxR : Indexed true archive.certs archive.equalities ys r.1)
    (leftEnd : ∃ p∈a::archive.records, p.toRight.1≤l.1) (rightEnd : ∃ p∈a::archive.records, r.1≤p.toLeft.1)
    (sides : roof (UpperChain S) l.1≤roof (UpperChain (discretize V G)) l.1 ∧ roof (UpperChain S) r.1≤roof (UpperChain (discretize V G)) r.1)
    (shrunk : upperClosure T⊆upperClosure V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (reverseCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (domains : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (arr : ColumnArray (UpperChain U)) (reverseArr : ColumnArray (UpperChain T)) (records : CandidateTable T)
    (valid : ∀ x∈Icc a.point.1 b.point.1, arr.Valid x ∧ reverseArr.Valid x)
    (csp : ℕ) (large : 125≤csp) (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G)
    (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (innerApart : (archive.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (outerSpacing : SpliceView.SpacedOn V G (fields archive.certs archive.equalities) (forwardZone S V G))
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (spacing : SpliceView.SpacedOn S K E (reverseZone S V G))
    (apart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z) :
    ∃ (n : Memory) (p q : End) (part : archive.Local p q), Trace (withCode pairCode)
      ⟨pairEntry,m.regs,m.heap⟩ ⟨pairEnd,n.regs,n.heap⟩ 203 m.heap.keys.card ∧ n.heap=m.heap ∧
      n.regs 7=.ptr (loc p) ∧ n.regs 0=.ptr (loc q) ∧ n.regs 1=m.regs 1 ∧ n.regs 9=m.regs 9 ∧
    ∃ (a : Updated T U G p) (found : List (SiteBand S T G)) (certs : List (List (CertifiedPiece S T G K)))
      (last : ColumnArray (UpperChain T)) (lookup : ℕ),
      ∃ pass : Pass (sharpWindows S U) part.live a arr found,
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
        let new := (archive.selected \ part.live.selected) ∪ next.selected
        PhaseEvent.selections es⊆next.selected ∧
        (∀ v∈part.live.selected, v∈interior (upperClosure T) → v∈next.selected) ∧
        ∃ secondWork, SecondCosts (sharpWindows T D) second secondWork ∧
        let view := arr.splitSites part.live.cuts
        203+part.before.energy+part.after.energy+view.work+(view.cuts.map (fun e => SplitArray.potential e.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
          lookup+SplitArray.potential last.keys.size+secondWork+z.rounds+next.energy+z.visits+z.rayWork+3*(∑ v∈S, (phase S T new v).credit csp) ≤
          SplitArray.potential arr.keys.size+SplitArray.potential reverseArr.keys.size+archive.energy+
          80*v.fresh.length+9739+3*∑ v∈S, (phase S V archive.selected v).credit csp := by
  have lr : l.1<r.1 := by
    have sorted := edit.before.increasing
    simp only [SpliceView.oldList,left,right,Option.toList_some,List.append_assoc,List.singleton_append] at sorted
    exact (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1 r (by simp)
  have zones (p q : End) (hl : Nearest false archive.certs archive.equalities p l.1) (hr : Nearest true archive.certs archive.equalities q r.1) :
      Ioo p.point.1 l.1 ⊆ forwardZone S V G ∧ Ioo r.1 q.point.1 ⊆ forwardZone S V G := by
    have le : p.point.1≤l.1 := (owner_before false p).trans hl.2.1
    have ge : r.1≤q.point.1 := neg_le_neg_iff.mp ((owner_before true q).trans hr.2.1)
    obtain ⟨part⟩ := archive.slice ((archive.index p).mp hl.1) ((archive.index q).mp hr.1) (le.trans_lt (lr.trans_le ge))
    have w := part.live.outside_wings left right part.indexed hl hr sides
    exact ⟨fun x hx => w x ⟨hx.1,hx.2.trans (lr.trans_le ge)⟩ (.inl ⟨l,left,hx.2⟩),
      fun x hx => w x ⟨(le.trans_lt lr).trans hx.1,hx.2⟩ (.inr ⟨r,right,hx.1⟩)⟩
  obtain ⟨nearA,locatedA⟩ := GuardIndex.nearest false archive.certs archive.equalities l.1 (by
    obtain ⟨z,h,le⟩ := leftEnd; exact ⟨z,(archive.index _).mpr h,le⟩)
  obtain ⟨nearB,locatedB⟩ := GuardIndex.nearest true archive.certs archive.equalities r.1 (by
    obtain ⟨z,h,le⟩ := rightEnd; exact ⟨z,(archive.index _).mpr h,neg_le_neg le⟩)
  obtain ⟨n,p,q,part,code,heap,lo,hi,packet,dir,nearL,nearR,width,covers⟩ :=
    pair archive loc xs ys l r m srcL srcR argL argR idxL idxR leftEnd rightEnd lr innerApart outerSpacing
      (fun p h _ hx => (zones p nearB h locatedB).1 hx) (fun q h _ hx => (zones nearA q locatedA h).2 hx)
  have wing := part.live.outside_wings left right part.indexed nearL nearR sides
  have below := surviving_guards edit left right nearL nearR
  have span_ : Icc p.point.1 q.point.1 ⊆ Icc a.point.1 b.point.1 := Icc_subset_Icc part.before.order part.after.order
  obtain ⟨start,found,certs,last,lookup,pass,eqs,second,search,tiles,framed,lp,rq,next,hp,hq,shape,z,es,cost,log,pivots,retain,work,paid,num⟩ :=
    renew_indexed_packet part.live gp dis cuts reverseCuts (clippedRegion_mono shrunk G) (fun x h => domains x (span_ h))
      below width arr reverseArr records (fun x h => (valid x (span_ h)).1) (fun x h => (valid x (span_ h)).2)
      oldGP oldDis archive.selected csp large covers shrunk edit left right wing E Q spacing apart marks belongs oldCuts archive.certs
      archive.equalities part.indexed nearL nearR innerApart formerCuts outerSpacing owners owned separate
  obtain ⟨ready,restored,sameMarks,credit⟩ := cost.restored next shape
  refine ⟨n,p,q,part,code,heap,lo,hi,packet,dir,start,found,certs,last,lookup,pass,eqs,second,search,tiles,framed,
    lp,rq,ready,hp,hq,restored,z,es,cost,log,sameMarks ▸ pivots,sameMarks ▸ retain,work,paid,?_⟩
  dsimp only at num ⊢
  rw [sameMarks,credit]
  have bank := part.account
  omega

end DCH.Merger.Physical.GuardSeek
