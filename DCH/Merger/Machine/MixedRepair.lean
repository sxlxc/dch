module

public import DCH.Merger.Machine.MixedGuardPair
import Mathlib.Tactic

/-! From two concrete physical neighbor descriptors, run both native sign
tests and directional lookups, then use the exact consumed archive to pay
the two ordinary refinements and identify the remaining extension sites. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.GuardSelect
open PointerMachine FingerTree.Code FingerTree.Code.Flow Historical Set Overlay GuardIndex GuardSeek
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "End" => SiteEnd S V G
local notation "R" => GuardSeek.Row S V G

local notation "U" => discretize T G
local notation "D" => discretize S K

theorem repair {a b : End} (archive : Sites table a b) (loc : End→ℕ) (xs ys : List R) (m : Memory)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (shown : v.old∈upperVertices (S∪V : Finset Point)) (different : v.old∉S) (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V))
    (ld : l.1∈Icc a.point.1 b.point.1) (rd : r.1∈Icc a.point.1 b.point.1)
    {al ar : ℕ} (ptrL : m.regs 0=.ptr al) (ptrR : m.regs 6=.ptr ar)
    (leftRow : Descriptor m.heap false loc xs archive.certs archive.equalities l.1 al)
    (rightRow : Descriptor m.heap true loc ys archive.certs archive.equalities r.1 ar)
    (srcL : Thread m.heap false loc xs) (srcR : Thread m.heap true loc ys)
    (idxL : Indexed false archive.certs archive.equalities xs l.1) (idxR : Indexed true archive.certs archive.equalities ys r.1)
    (before : ∃ p∈a::archive.records, p.toRight.1≤l.1) (after_ : ∃ p∈a::archive.records, r.1≤p.toLeft.1)
    (apart : (archive.certs : Set (PointCertificate S V G)).PairwiseDisjoint PointCertificate.interval)
    (spacing : SpliceView.SpacedOn V G (fields archive.certs archive.equalities) (forwardZone S V G))
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (shrunk : upperClosure T⊆upperClosure V) (owners : SpliceView.AnchorOwners v) (owned : owners.Correct G)
    (separate : (G : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure V)))
    (domains : ∀ x∈Icc a.point.1 b.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (arr : ColumnArray (UpperChain U)) (revArr : ColumnArray (UpperChain T)) (tab : CandidateTable T)
    (valid : ∀ x∈Icc a.point.1 b.point.1, arr.Valid x ∧ revArr.Valid x) (csp : ℕ) (large : 125≤csp)
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (E : Finset Point) (Q : Finset (PointCertificate V S K)) (innerSpaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (revApart : (Q : Set (PointCertificate V S K)).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z) :
    ∃ (n : Memory) (p q : End) (part : archive.Local p q), Trace (withCode switchedPair)
      ⟨beginPair,m.regs,m.heap⟩ ⟨endPair,n.regs,n.heap⟩ 215 m.heap.keys.card ∧ n.heap=m.heap ∧
      n.regs 7=.ptr (loc p) ∧ n.regs 0=.ptr (loc q) ∧ n.regs 1=m.regs 1 ∧ n.regs 9=m.regs 9 ∧
    ∃ (start : Updated T U G p) (F : List (SiteBand S T G)) (pass : Pass (sharpWindows S U) part.live start arr F)
      (z : Expenses) (log : List (PhaseEvent S T G)),
      start.current.inversions=(if (arr.vertical p.point.1).2<p.point.2 then 1 else 0) ∧
      SiteBand.Tiling U p.point.1 q.point.1 F ∧ Account (sharpWindows S U) pass z log ∧
      DispatchLog (sharpWindows S U) p.point.1 q.point.1 log ∧ SavedCredit table F z.saved ∧
      (∀ u : Point, u.1∈Icc p.point.1 q.point.1 → ((∃ e∈F.flatMap SiteBand.handles, e.point=u) ↔ u∈upperHull S ∧ u∈upperHull T)) ∧
      PhaseEvent.selections log⊆siteOrigins F ∧
      (∀ z∈part.live.selected, z∈interior (upperClosure T) → z∈siteOrigins F) ∧
      let fused := SiteBand.fuse F
      let core := fused.filter (fun b => !b.fringe)
      (fused.filter SiteBand.fringe).length ≤ 2 ∧
      (∀ b ∈ fused, (b.leftCut=true → b.lo=p.point.1) ∧ (b.rightCut=true → b.hi=q.point.1)) ∧
      ∃ (result : List (List (CertifiedPiece S T G K))) (last : ColumnArray (UpperChain T)) (look : ℕ)
        (trace : StoredSecond (sharpWindows T D) tab revArr core last result look) (effort : ℕ),
      core.Forall₂ (fun b ps => CertifiedPiece.Tiles b.lo b.hi ps) result ∧ SecondCosts (sharpWindows T D) trace effort ∧
      let new := (archive.selected \ part.live.selected)∪siteOrigins F
      let view := arr.splitSites part.live.cuts
      215+view.work+(view.cuts.map (fun row => SplitArray.potential row.1.keys.size)).sum+SplitArray.potential view.last.keys.size+
        z.rounds+z.saved+z.visits+z.rayWork+look+effort+SplitArray.potential last.keys.size+part.before.energy+part.after.energy+3*(∑ z∈S, (phase S T new z).credit csp) ≤
        SplitArray.potential arr.keys.size+SplitArray.potential revArr.keys.size+archive.energy+80*v.fresh.length+9751+3*(∑ z∈S, (phase S V archive.selected z).credit csp) := by
  obtain ⟨n,p,q,part,code_,heap,pl,pq,packet,dir,lp,rq,_,_⟩ := pair archive loc xs ys m edit left right shown different cuts ld rd ptrL ptrR leftRow rightRow srcL srcR idxL idxR before after_ apart spacing
  have span_ : Icc p.point.1 q.point.1 ⊆ Icc a.point.1 b.point.1 := Icc_subset_Icc part.before.order part.after.order
  obtain ⟨start,F,pass,z,log,height,tile,account,events,saved,eqs,marked,kept,fringe,ends,result,last,look,trace,work,cover,paid,budget⟩ :=
    Sites.twoPhases part edit left right lp rq oldGP oldDis gp dis cuts shrunk owners owned separate apart spacing
      (fun x h => domains x (span_ h)) arr (fun x h => (valid x (span_ h)).1) csp large oldCuts revArr (fun x h => (valid x (span_ h)).2)
      tab E Q innerSpaced revApart marks belongs
  refine ⟨n,p,q,part,code_,heap,pl,pq,packet,dir,start,F,pass,z,log,height,tile,account,events,saved,eqs,marked,kept,fringe,ends,
    result,last,look,trace,work,cover,paid,?_⟩
  dsimp only at budget ⊢
  omega

end DCH.Merger.Physical.GuardSelect
