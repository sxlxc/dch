module

public import DCH.Merger.ReverseJobLimits
import Mathlib.Tactic

/-! An inward scan stops at a genuine crossing, or at the other shield in the joined case. Consequently it cannot end partway through a strictly reversed interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReverseJobs

variable {V : Finset Point} {K : Finset Shortcut} {source : CandidateTable V} {tab : CandidateTable T}
  {p q r : SiteEnd T S K} {s : HeldSites tab p q} {n t time : ℕ} {x : ℝ}
  {v : SpliceView} {d : Bool}
local notation "R" => discretize S K
local notation "D" => UpperChain R
local notation "End" => SiteEnd T S K
local notation "Old" => SiteEnd V S K
local notation "Y" => EdgeEquality T S K
local notation "Y₀" => EdgeEquality V S K
local notation "C" => PointCertificate V S K
local notation "U" => PointCertificate T S K
local notation "Inv" => StoredBand T S K
local notation "Block" => HeldSegment S K tab
local notation "Prior" => HeldSegment S K source

variable {table : CandidateTable S} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands} {block : HeldSegment S K tab}
  {blocks : List (HeldSegment S K tab)} {js : List Job}

variable {read : GuardAccess} {low high hit : Point} {was : List (HeldSegment S K source)}
  {stream : List (SiteBand S T H)} {core out rest : List (HeldSegment S K tab)}
  {l r' : Point} {f g : EdgeEquality S T H} {m k : HeldSegment S K source}
  {i j : PointCertificate V S K} {h z : PointCertificate T S K}
  {left right : EdgeEquality V S K} {e e' : EdgeEquality T S K}

open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
open ShortcutRuns (JumpTable)
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {count : ℕ} {patch : ArchivePatch part ss count}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}
  {old : List CutGuard} {edge : Fields} {links : CutGuard → ShortcutRuns.Links} {N : Finset Shortcut}

local notation "MR" => fields rev.selections rev.crossings
local notation "region" => reverseZone S T H
local notation "model_" => RoofSite S T (discretize T H) H (Prod.fst a₀.point) (Prod.fst b₀.point)
local notation "phaseModel" => RoofSite S T (discretize T H) H (Prod.fst i₀.point) (Prod.fst j₀.point)
local notation "low_" => i₀.point
local notation "high_" => j₀.point
local notation "X" => EdgeEquality S T H
variable {fr : FringeInput part prior v l r' T} {sweep : Sweep}

def Avoids (js : List Job) (x : ℝ) : Prop := ∀j∈js,x∉Icc j.lo j.hi

theorem avoids (valid : ∀j∈js,j.Valid T S K E Z) (off : OffJobs js x)
    (missing : ¬MarkedColumn E x) : Avoids js x := by
  intro j mj pos
  obtain ⟨⟨p,mp,l⟩,⟨q,mq,r⟩⟩ := (valid j mj).ends
  exact off _ mj ⟨lt_of_le_of_ne pos.1 (fun eq => missing ⟨_,mp,l.trans eq⟩),
    lt_of_le_of_ne pos.2 (fun eq => missing ⟨_,mq,r.trans eq.symm⟩)⟩

theorem no_crossing (model : phaseModel) (e : X)
    (range : e.point.1∈Icc i₀.point.1 j₀.point.1) : e.point.1∉region :=
  fun below => (show roof (UpperChain (discretize T H)) e.point.1<roof (UpperChain S) e.point.1 from below).ne
    ((model.frontier_height e.facing range).symm.trans e.height)

theorem left_stop (act : LeftJobs T low_ high_ prior.blocks stream js)
    (fr : FringeInput part prior v l r' T) (model : phaseModel)
    (tile : SiteBand.Tiling (discretize T H) i₀.point.1 j₀.point.1 stream)
    (last : x≤r'.1) (neg : Icc i₀.point.1 x⊆region) (off : Avoids js x) :
    ∃m∈prior.blocks,m.b.point=low_ ∧ ∃j∈js,LeftLimit (T:=T) m j.lo ∧ x<j.lo := by
  obtain ⟨m,mm,key,j,mj,limit,stop⟩ := act
  refine ⟨m,mm,key,j,mj,limit,lt_of_not_ge (fun le => off j mj ⟨le,?_⟩)⟩
  rcases stop with ⟨e,hit,eq⟩|⟨k,_,edge,bound⟩
  · rw [eq]
    have rng : e.point.1∈Icc i₀.point.1 j₀.point.1 := by
      rcases hit with same|mem
      · rw [same];exact ⟨le_rfl,fr.width.le⟩
      · obtain ⟨_,_,lt,hi⟩ := tile.restrictions _ mem
        exact ⟨lt.le,hi⟩
    exact le_of_not_gt fun lt => no_crossing model e rng (neg ⟨rng.1,lt.le⟩)
  · exact last.trans (bound.extent fr edge).1

theorem right_stop (act : RightJobs T low_ high_ prior.blocks stream js)
    (fr : FringeInput part prior v l r' T) (model : phaseModel)
    (tile : SiteBand.Tiling (discretize T H) i₀.point.1 j₀.point.1 stream)
    (first : l.1≤x) (neg : Icc x j₀.point.1⊆region) (off : Avoids js x) :
    ∃m∈prior.blocks,m.a.point=high_ ∧ ∃j∈js,RightLimit (T:=T) m j.hi ∧ j.hi<x := by
  obtain ⟨m,mm,key,j,mj,limit,stop⟩ := act
  refine ⟨m,mm,key,j,mj,limit,lt_of_not_ge (fun le => off j mj ⟨?_,le⟩)⟩
  rcases stop with ⟨e,hit,eq⟩|⟨k,_,edge,bound⟩
  · rw [eq]
    have rng : e.point.1∈Icc i₀.point.1 j₀.point.1 := by
      rcases hit with same|mem
      · rw [same];exact ⟨fr.width.le,le_rfl⟩
      · obtain ⟨_,lo,lt,_⟩ := tile.restrictions _ mem
        exact ⟨lo,lt.le⟩
    exact le_of_not_gt fun lt => no_crossing model e rng (neg ⟨lt.le,rng.2⟩)
  · exact (bound.extent fr edge).1.trans first

end ReverseJobs

end DCH.Merger
