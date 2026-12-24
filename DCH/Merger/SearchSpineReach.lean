module

public import DCH.Merger.SearchSpineBracket
public import DCH.Merger.ReverseJobCover
import Mathlib.Tactic

/-! Every emitted reverse block meets the closed working slab.
A block may extend past one side only if that side was opened. -/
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

open ReverseWing ReverseJobs CreateShortcuts Links
variable {l r' : Point} {m : HeldSegment S K source} {at_ : ℝ}
  {js : List Job} {stream : List (SiteBand S T H)}

variable {i j hit : Point} {b₁ : HeldSegment S K tab} {edge : EdgeEquality S T H}
  {core side : List (HeldSegment S K tab)} {was : List (HeldSegment S K source)}
local notation "Block" => HeldSegment S K tab
local notation "Bnd" => SiteBand S T H

structure Reaches (v : SpliceView) (i j : Point) (b : Block) : Prop where
  lo : i.1≤b.b.point.1
  hi : b.a.point.1≤j.1
  left : b.a.point.1< i.1 → inward v false i=true
  right : j.1<b.b.point.1 → inward v true j=true

theorem reverse_band {bs : List (SiteBand S T H)}
    (r : Opposite (K:=K) tab bs) (m : b₁∈r.blocks) :
    ∃e f, SiteBand.reversed (.equality e) (.equality f)∈bs ∧
      b₁.a.point=e.point ∧ b₁.b.point=f.point := by
  induction r with
  | done => cases m
  | forward _ _ _ ih =>
    obtain ⟨e,f,mem,eq⟩ := ih m
    exact ⟨e,f,.tail _ mem,eq⟩
  | reverse e f _ _ low high _ _ ih =>
    rcases List.mem_cons.mp m with eq|later
    · subst b₁; exact ⟨e,f,List.mem_cons_self,low,high⟩
    · obtain ⟨x,y,mem,eq⟩ := ih later
      exact ⟨x,y,.tail _ mem,eq⟩

theorem closed_reach {raw : List (SiteBand S T H)}
    (tile : SiteBand.Tiling (discretize T H) i.1 j.1 (SiteBand.fuse raw))
    (r : Opposite (K:=K) tab (closedBands raw)) (m : b₁∈r.blocks) : Reaches v i j b₁ := by
  obtain ⟨e,f,mem,low,high⟩ := reverse_band r m
  obtain ⟨_,lo,w,hi⟩ := tile.restrictions _ (List.mem_filter.mp mem).1
  have front : i.1≤b₁.a.point.1 := by rw [low]; exact lo
  have back : b₁.b.point.1≤j.1 := by rw [high]; exact hi
  exact ⟨front.trans b₁.cells.order,b₁.cells.order.trans back,fun h => (h.not_ge front).elim,
    fun h => (h.not_ge back).elim⟩

theorem left_reach (tile : SiteBand.Tiling (discretize T H) i.1 j.1 stream)
    (width : i.1<j.1) (on : inward v false i=true)
    (hit : AtBoundary false i stream edge) (run : OpenRead v read false m edge.point side n)
    (mem : b₁∈side) : Reaches v i j b₁ := by
  have pos : edge.point.1∈Icc i.1 j.1 := by
    rcases hit with eq|h
    · rw [eq];exact ⟨le_rfl,width.le⟩
    · obtain ⟨_,_,lt,hi⟩ := tile.restrictions _ h
      exact ⟨lt.le,hi⟩
  have same : b₁.b.point=edge.point := by
    generalize edge.point=p at run ⊢
    cases run
    cases List.mem_singleton.mp mem
    rfl
  rw [←same] at pos
  exact ⟨pos.1,b₁.cells.order.trans pos.2,fun _ => on,fun h => (h.not_ge pos.2).elim⟩

theorem right_reach (tile : SiteBand.Tiling (discretize T H) i.1 j.1 stream)
    (width : i.1<j.1) (on : inward v true j=true)
    (hit : AtBoundary true j stream edge) (run : OpenRead v read true m edge.point side n)
    (mem : b₁∈side) : Reaches v i j b₁ := by
  have pos : edge.point.1∈Icc i.1 j.1 := by
    rcases hit with eq|h
    · rw [eq];exact ⟨width.le,le_rfl⟩
    · obtain ⟨_,lo,lt,_⟩ := tile.restrictions _ h
      exact ⟨lo,lt.le⟩
  have same : b₁.a.point=edge.point := by
    generalize edge.point=p at run ⊢
    cases run
    cases List.mem_singleton.mp mem
    rfl
  rw [←same] at pos
  exact ⟨pos.1.trans b₁.cells.order,pos.2,fun h => (h.not_ge pos.1).elim,fun _ => on⟩

end Spine
end DCH.Merger.ReversePatch
