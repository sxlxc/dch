module
public import DCH.Unified.Merger.DisjointCoreWindow.FringeFacts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

open Historical Overlay GuardIndex Set

variable {S V T : Finset Point} {H L : Finset Shortcut} {view : SpliceView}
  {left right : Point} {own : SpliceView.AnchorOwners view}
  {tab : CandidateTable S} {priorTab : CandidateTable V} {low high : SiteEnd S V H}

structure ArchiveGuards (archive : Sites tab low high)
    (back : Opposite (K:=L) priorTab archive.bands) (view : SpliceView)
    (left right : Point) (T : Finset Point) : Prop where
  low_mem : left.1 ∈ Icc low.point.1 high.point.1
  high_mem : right.1 ∈ Icc low.point.1 high.point.1
  start : ∃ p ∈ low::archive.records, key false (face false p).1 ≤ key false left.1
  finish : ∃ q ∈ low::archive.records, key true (face true q).1 ≤ key true right.1
  span : InnerSpan (UpperChain (discretize V H)) view.old.1
  above : roof (UpperChain S) view.old.1 < roof (UpperChain (discretize V H)) view.old.1
  domains : ∀ x ∈ Icc low.point.1 high.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x
  apart : (archive.certs : Set (PointCertificate S V H)).PairwiseDisjoint PointCertificate.interval
  spaced : SpliceView.SpacedOn V H (fields archive.certs archive.equalities) (forwardZone S V H)
  reverseApart : (back.selections : Set (PointCertificate V S L)).PairwiseDisjoint PointCertificate.interval
  reverseSpaced : SpliceView.SpacedOn S L (fields back.selections back.crossings) (reverseZone S V H)
  marks : Historical.ReverseMarks S V H (fields back.selections back.crossings)
  belongs : ∀ z ∈ fields back.selections back.crossings,
    z ∈ MarkerGap.selectedMarkers back.selections ∨ ∃ e : EdgeEquality S V H, e.point = z

/-- Given a paired historical archive and its guard invariants, construct
the two guard choices and split the actual archive at their records. -/
theorem FringeFacts.localFringe
    (facts : FringeFacts S V T H L view left right own)
    {archive : Sites tab low high} {back : Opposite (K:=L) priorTab archive.bands}
    (guards : ArchiveGuards archive back view left right T) :
    ∃ p q, ∃ part : archive.Local p q, Nonempty (FringeInput part back view left right T) ∧
      p.point.1 < view.old.1 ∧ view.old.1 < q.point.1 ∧ part.live.bands ≠ [] := by
  have before := (facts.valid.old_left_link facts.west).2.2.1
  have after_ := neg_lt_neg (facts.valid.old_right_link facts.east).2.2.1
  obtain ⟨p,lp⟩ := archive.choose false left.1 view.old.1 before guards.low_mem guards.span
    guards.above guards.start
  obtain ⟨q,rq⟩ := archive.choose true right.1 view.old.1 after_ guards.high_mem guards.span
    guards.above guards.finish
  have a : p.point.1 < view.old.1 := lp.bound before
  have b : view.old.1 < q.point.1 := neg_lt_neg_iff.mp (rq.bound after_)
  obtain ⟨part⟩ := archive.slice ((archive.index _).mp lp.record)
    ((archive.index _).mp rq.record) (a.trans b)
  have dom (x : ℝ) (m : x ∈ Icc p.point.1 q.point.1) :=
    guards.domains x ⟨part.before.order.trans m.1,m.2.trans part.after.order⟩
  let input : FringeInput part back view left right T :=
    ⟨facts.valid,facts.west,facts.east,guards.low_mem,guards.high_mem,lp,rq,facts.oldGP,
      facts.oldDis,facts.gp,facts.dis,facts.cuts,facts.rev,facts.shrink,dom,own,facts.owned,
      facts.separate,guards.apart,guards.spaced,guards.reverseApart,guards.reverseSpaced,
      guards.marks,guards.belongs⟩
  refine ⟨p,q,part,⟨input⟩,a,b,?_⟩
  suffices ∀ {i j : SiteEnd S V H} (live : Sites tab i j), i.point.1 < j.point.1 →
      live.bands ≠ [] from this part.live (a.trans b)
  intro i j live width
  cases live with
  | done => exact (lt_irrefl _ width).elim
  | step => exact List.cons_ne_nil _ _

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
