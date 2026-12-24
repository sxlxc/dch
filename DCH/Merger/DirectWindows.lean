module

public import DCH.Merger.KnownRange
import Mathlib.Tactic

/-! The splitter pivot and the two popped ends of an inverted site
supply the incident edge ranks for every inner-chain scan. No rank
comparison on the unchanged inner chain is executed in the recursion. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "Ev" => PhaseEvent S T H
local notation "L" => UpperChain S
local notation "ord" => upperChain_increasing S

/-- Difference lists implement constant-time concatenation of the two
subtree schedules. They are consumed once in scan order. -/
structure DirectWindows (S T : Finset Point) (H : Finset Shortcut) (events : List (PhaseEvent S T H)) where
  emit : List (EventViews (UpperChain S)) → List (EventViews (UpperChain S))
  added : ∀ tail, emit tail = emit [] ++ tail
  fits : List.Forall₂ EventViews.Fits (emit []) events
  work : ℕ
  cost : work ≤ 16*events.length

namespace DirectWindows
variable {F G : List (PhaseEvent S T H)}

def empty : DirectWindows S T H [] := ⟨id,fun _ => rfl,.nil,0,by simp⟩

def node (l : DirectWindows S T H F) (r : DirectWindows S T H G) (v : EventViews L) (e : Ev) (fit : v.Fits e)
    (charge : ℕ) (paid : charge≤16) : DirectWindows S T H (F++e::G) where
  emit tail := l.emit (v :: r.emit tail)
  added tail := by rw [l.added (v::r.emit tail),r.added tail,l.added (v::r.emit [])]; simp
  fits := by rw [l.added]; exact List.rel_append l.fits (.cons fit r.fits)
  work := l.work+r.work+charge
  cost := by have := l.cost; have := r.cost; simp; omega

end DirectWindows

def RecordedEvents.direct {w : EdgeWindows S U} {p q : End} {s es} (log : RecordedEvents w p q s es)
    (tab : CandidateTable S) (rows : SliceRows p.point q.point s.rows)
    (frame : CandidateFrame tab p.point q.point s.rows) (inner : AlignedArray L p.point.1 q.point.1) : DirectWindows S T H es := by
  induction log with
  | stop => exact .empty
  | @selected s p q F G f a c same l r _ _ il ir =>
    obtain ⟨_,_,lRows,rRows⟩ := a.geometry rows
    obtain ⟨lf,rf⟩ := frame.ssplit a.rank a.bound
    have h : c.origin.1 ∈ Icc p.point.1 q.point.1 := ⟨l.1.le,r.1.le⟩
    have lr : SliceRows p.point c.origin a.left := same ▸ lRows
    have rr : SliceRows c.origin q.point a.right := same ▸ rRows
    have lframe : CandidateFrame tab p.point c.origin a.left := same ▸ lf
    have rframe : CandidateFrame tab c.origin q.point a.right := same ▸ rf
    have atRank := lframe.past_rank lr h.1 inner.store (inner.valid _ h)
    let cut := inner.splitAtRank ord c.origin.1 a.left.past h atRank
    let front := il lr lframe cut.left
    let back := ir rr rframe cut.right
    exact .node front back cut.views (.selected p.point.1 q.point.1 a.row c) ⟨rfl,congrArg Prod.fst same,rfl⟩ (cut.work+4) (by change 8 ≤ 16; decide)
  | @inverted s p q F G f a e g hit _ _ il ir =>
    obtain ⟨pos,_,lRows,rRows⟩ := a.geometry rows
    obtain ⟨lf,rf⟩ := frame.ssplit a.rank a.bound
    have h := Ioo_subset_Icc_self pos
    have midRank := lf.past_rank lRows pos.1.le inner.store (inner.valid _ h)
    let center := inner.splitAtRank ord a.row.p.1 a.left.past h midRank
    have lpos : e.point.1 ∈ Icc p.point.1 a.row.p.1 := ⟨hit.left.1,hit.left.2.le⟩
    have rpos : g.point.1 ∈ Icc a.row.p.1 q.point.1 := ⟨hit.right.1.le,hit.right.2⟩
    let leftRows := (trimSlice .high e.point.1 a.left).1
    let rightRows := (trimSlice .low g.point.1 a.right).1
    have lr := lRows.trimHigh e.point hit.left.2.le
    have rr := rRows.trimLow g.point hit.right.1.le
    have leftFrame := lf.trimHigh e.point hit.left.2.le
    have rightFrame := rf.trimLow g.point hit.right.1.le
    have leftRank := leftFrame.past_rank lr lpos.1 center.left.store (center.left.valid _ lpos)
    have rightRank := rightFrame.first_rank rr rpos.2 center.right.store (center.right.valid _ rpos) (fun _ hv => g.no_vertex hv)
    let leftCut := center.left.splitAtRank ord e.point.1 leftRows.past lpos leftRank
    let rightCut := center.right.splitAtRank ord g.point.1 rightRows.first rpos rightRank
    let front := il lr leftFrame leftCut.left
    let back := ir rr rightFrame rightCut.right
    exact .node front back center.views (.inverted p.point.1 q.point.1 a.row e g) ⟨rfl,rfl,rfl⟩ (center.work+leftCut.work+rightCut.work+4) (by change 16 ≤ 16; rfl)

end DCH.Merger
