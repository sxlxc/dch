module

public import DCH.Merger.SearchSpineRegistered
public import DCH.Merger.SearchSpineBoundaries
public import DCH.Merger.SearchSpineStopSlice
public import DCH.Merger.SearchSpineRays
import Mathlib.Tactic

/-! The interior crossing tickets fit in the same emitted interval
as the splitters. The two old wings continue to point at their
original public handles. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {v : SpliceView} {read : GuardAccess} {blocks : List (HeldSegment S K tab)}
  {hd : Opposite (K:=K) source part.before.bands} {md : Opposite (K:=K) source part.live.bands}
  {tl : Opposite (K:=K) source part.after.bands}

open Links Physical Physical.BridgeCode.CertificateDifference
variable {g : Store} {heap : FingerTree.Code.Storage} {pub now : Point → EndRow} {ids : Markers}
  {left right : Bool} {k : Cut}

theorem survived_elsewhere (phase : PhaseStream patch arr phaseWork)
    (m : c∈crossingPoints ss) (off : c∉interior patch.window.live) : c∈crossingPoints hist := by
  by_contra lost
  have extra : c∈(crossingPoints ss).toFinset \ (crossingPoints hist).toFinset := by simp [m,lost]
  rw [patch.local_differences.2] at extra
  obtain ⟨inside,away⟩ := Finset.mem_sdiff.mp extra
  have old_ : patch.old.low.point.1<patch.old.high.point.1 := by
    rw [←patch.lowColumn,←patch.highColumn]; exact phase.span
  rw [List.mem_toFinset,interior_append _ phase.span] at inside
  apply away
  rw [List.mem_toFinset,interior_append _ old_,←patch.highOwner]
  exact List.mem_append_right _ ((List.mem_append.mp inside).resolve_left off)

theorem Window.tickets (win : Window a₀.point b₀.point i₀.point j₀.point left right k)
    (phase : PhaseStream patch arr phaseWork) (wide : i₀.point.1<j₀.point.1)
    (cv : Cover ss rev k.after) :
    ∃l r, Line l r k.fresh ∧ l.1<r.1 ∧ interior patch.window.live⊆stops l k.fresh := by
  obtain ⟨l,r,pre,old,post,lo,hi⟩ := win.located
  have before := pre.append (old.append post)
  have line := cv.1
  rw [(frame patch).1,(frame patch).2.1] at line
  obtain ⟨l',x,y⟩ := Line.split line
  obtain ⟨r',fresh,z⟩ := y.split
  cases pre.ends x
  cases post.starts z
  have low := lo.le before
  have high := hi.le before
  refine ⟨_,_,fresh,low.trans_lt (wide.trans_le high),?_⟩
  intro q mem
  obtain ⟨a,b⟩ := interior_between phase mem
  have all := cv.stops (local_crossing patch.window (interior_right mem))
  rw [(frame patch).1] at all
  exact pre.stop_slice fresh post all ⟨low.trans a,b.trans high⟩

theorem register_initial (cv : Cover ss rev xs) (valid : Valid g xs) (wide : u.point.1<w.point.1)
    (rows : ∀q∈crossingPoints ss,Column heap ((pub q).addr,q.1)) :
    let out := register g heap ids xs (handles pub (crossingPoints ss))
    Labelled ss out.ret pub ∧ out.time≤26*xs.length+27 := by
  obtain ⟨put,time⟩ := register_exact (ids:=ids) cv.1 valid (List.Subset.refl _) cv.1 wide
    ss.crossing_order (fun _ m => cv.stops m) rows
  exact ⟨fun q m => (put q).trans (ite_eq_left m),time⟩

theorem register_edited (phase : PhaseStream patch arr phaseWork)
    (win : Window a₀.point b₀.point i₀.point j₀.point left right k)
    (wide : i₀.point.1<j₀.point.1) (cv : Cover ss rev k.after) (valid : Valid g k.after)
    (prior : Labelled hist ids pub)
    (keep : ∀q∈crossingPoints hist,(now q).addr=(pub q).addr)
    (rows : ∀q∈interior patch.window.live,Column heap ((now q).addr,q.1)) :
    let out := register g heap ids k.fresh (handles now (interior patch.window.live))
    Labelled ss out.ret now ∧ out.time≤26*k.fresh.length+27 := by
  obtain ⟨l,r,line,width,all⟩ := win.tickets phase wide cv
  have jobs := right_order patch.window.live
  rw [interior_append _ phase.span] at jobs
  obtain ⟨put,time⟩ := register_exact (ids:=ids) cv.1 valid (fresh_sub k) line width
    (List.pairwise_append.mp jobs).1 all rows
  refine ⟨?_,time⟩
  intro q m
  rw [put]
  split
  · rfl
  next away =>
    have same := survived_elsewhere phase m away
    rw [(frame patch).2.1,prior _ same,keep _ same]

end Spine
end DCH.Merger.ReversePatch
