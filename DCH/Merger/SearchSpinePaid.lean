module

public import DCH.Merger.SearchSpineBracket
public import DCH.Merger.ReverseJobCover
import Mathlib.Tactic

/-! There is no unpaid reverse query between the working guards.
A reverse component meeting a guard belongs to the corresponding wing
job, including when the two wing jobs are joined. -/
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

local notation "active" => reverseZone S T H
local notation "slab" => Icc (Prod.fst (SiteEnd.point i₀)) (Prod.fst (SiteEnd.point j₀))
local notation "model_" => RoofSite S T (discretize T H) H (Prod.fst (SiteEnd.point a₀)) (Prod.fst (SiteEnd.point b₀))
local notation "local_" => RoofSite S T (discretize T H) H (Prod.fst (SiteEnd.point i₀)) (Prod.fst (SiteEnd.point j₀))


theorem left_paid (fr : FringeInput part prior v l r' T) (cv : Cover hist prior xs)
    (act : LeftJobs T i₀.point j₀.point prior.blocks stream js)
    (model : local_) (tile : SiteBand.Tiling (discretize T H) i₀.point.1 j₀.point.1 stream)
    (pos : at_∈slab) (neg : Icc i₀.point.1 at_⊆active) (off : Avoids js at_) : False := by
  obtain ⟨m,m₀,low,j,mj,lim,stop⟩ := act
  obtain ⟨_,_,_,_,_,_,_,_,lt,_⟩ := left_pair fr m₀ low lim cv
  refine off j mj ⟨lt.le.trans pos.1,?_⟩
  rcases stop with ⟨e,hit,eq⟩|⟨k,k₀,high,bound⟩
  · rw [eq]
    have rng : e.point.1∈slab := by
      rcases hit with same|mem
      · rw [same];exact ⟨le_rfl,fr.width.le⟩
      · obtain ⟨_,_,lo,hi⟩ := tile.restrictions _ mem
        exact ⟨lo.le,hi⟩
    exact le_of_not_gt fun h => no_crossing model e rng (neg ⟨rng.1,h.le⟩)
  · obtain ⟨_,_,_,_,_,_,_,_,gt,_⟩ := right_pair fr k₀ high bound cv
    exact pos.2.trans gt.le

theorem right_paid (fr : FringeInput part prior v l r' T) (cv : Cover hist prior xs)
    (act : RightJobs T i₀.point j₀.point prior.blocks stream js)
    (model : local_) (tile : SiteBand.Tiling (discretize T H) i₀.point.1 j₀.point.1 stream)
    (pos : at_∈slab) (neg : Icc at_ j₀.point.1⊆active) (off : Avoids js at_) : False := by
  obtain ⟨m,m₀,high,j,mj,lim,stop⟩ := act
  obtain ⟨_,_,_,_,_,_,_,_,gt,_⟩ := right_pair fr m₀ high lim cv
  refine off j mj ⟨?_,pos.2.trans gt.le⟩
  rcases stop with ⟨e,hit,eq⟩|⟨k,k₀,low,bound⟩
  · rw [eq]
    have rng : e.point.1∈slab := by
      rcases hit with same|mem
      · rw [same];exact ⟨fr.width.le,le_rfl⟩
      · obtain ⟨_,lo,hi,_⟩ := tile.restrictions _ mem
        exact ⟨lo,hi.le⟩
    exact le_of_not_gt fun h => no_crossing model e rng (neg ⟨h.le,rng.2⟩)
  · obtain ⟨_,_,_,_,_,_,_,_,lt,_⟩ := left_pair fr k₀ low bound cv
    exact lt.le.trans pos.1

theorem core_paid (yes : Supplied phase v prior tab js)
    (fr : FringeInput part prior v l r' T) (model : model_)
    (neg : at_∈active) (off : Avoids js at_) : at_∉slab := by
  obtain ⟨xs,cv⟩ := cover hist prior
  obtain ⟨inner,windows⟩ := yes
  have loc := model.restrict part.before.order part.after.order
  have clean := SiteBand.fuse_correct phase.tiling loc
  intro pos
  rcases open_gap clean inner windows.covered fr.width pos neg off with left|right
  · rcases fr.first.location false with far|⟨e,eq,on_⟩
    · exact (left ⟨le_rfl,pos.1⟩).not_ge (fr.retained_left far model).2
    · have on : l.1< i₀.point.1 := by rw [eq]; exact on_
      exact left_paid fr cv (windows.left (inward_left fr.left on)) loc clean.tiling pos left off
  · rcases fr.last.location true with far|⟨e,eq,on_⟩
    · exact (right ⟨pos.2,le_rfl⟩).not_ge (fr.retained_right (neg_le_neg_iff.mp far) model).2
    · have on : j₀.point.1<r'.1 := by rw [eq]; exact neg_lt_neg_iff.mp on_
      exact right_paid fr cv (windows.right (inward_right fr.right on)) loc clean.tiling pos right off

end Spine
end DCH.Merger.ReversePatch
