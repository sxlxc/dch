module

public import DCH.Merger.SearchSpineStill
public import DCH.Merger.SearchSpineFormer
import Mathlib.Tactic

/-! Only the two adjacent cells of an inward guard extend the
write interval past that guard. On this extension the active direction
has no queries. The reverse job reaches all the way back to the ray. -/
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


variable {d : Point} {N : Finset Shortcut} {range : Set ℝ}

variable {L R : Point} {α β : Signal} {k : Cut} {ptr : Ref}

structure Shoulders (S V : Finset Point) (H : Finset Shortcut)
    (L R i j : Point) (α β : Signal) (js : List Job) : Prop where
  left : L=i ∨ (Ioo L.1 i.1⊆reverseZone S V H ∧
    ∃h∈js,h.lo=α.right ∧ h.lo< i.1 ∧ i.1≤h.hi)
  right : R=j ∨ (Ioo j.1 R.1⊆reverseZone S V H ∧
    ∃h∈js,h.hi=β.left ∧ j.1<h.hi ∧ h.lo≤j.1)

theorem shoulders (s : Stretch k a₀.point b₀.point L R α β)
    (cv : Cover hist prior k.before)
    (fr : FringeInput part prior v l r' T)
    (yes : Supplied phase v prior tab js)
    (model : model_)
    (low : Near k.before (inward v false i₀.point) L i₀.point)
    (high : Near k.before (inward v true j₀.point) j₀.point R) :
    Shoulders S V H L R i₀.point j₀.point α β js := by
  obtain ⟨inner,jobs⟩ := yes
  have tile := (SiteBand.fuse_correct phase.tiling (model.restrict part.before.order part.after.order)).tiling
  constructor
  · cases on : inward v false i₀.point <;> rw [on] at low
    · left; cases low; rfl
    right
    obtain ⟨m,mem,key,j,mj,lim,stop⟩ := jobs.left on
    obtain ⟨x,one,y,two,meet,last,fee,bot,lt,_⟩ := left_pair fr mem key lim cv
    have first := low.start cv.1 one two meet last
    rw [s.left_origin one first] at fee
    refine ⟨?_,j,mj,fee.symm,lt,?_⟩
    · rw [first] at bot
      exact (Ioo_subset_Ioo bot (congrArg Prod.fst key.symm).le).trans (old_negative hist prior mem)
    · rcases stop with ⟨e,h,eq⟩|⟨m',m₀,top,bnd⟩
      · rw [eq]
        rcases h with same|hit
        · rw [same]
        · obtain ⟨_,_,lt',_⟩ := tile.restrictions _ hit
          exact lt'.le
      · obtain ⟨_,_,_,_,_,_,_,_,gt,_⟩ := right_pair fr m₀ top bnd cv
        exact fr.width.le.trans gt.le
  · cases on : inward v true j₀.point <;> rw [on] at high
    · left; cases high; rfl
    right
    obtain ⟨m,mem,key,j,mj,lim,stop⟩ := jobs.right on
    obtain ⟨x,one,y,two,meet,first,fee,top,gt,_⟩ := right_pair fr mem key lim cv
    have last := high.stop cv.1 one two meet first
    rw [s.right_origin two last] at fee
    refine ⟨?_,j,mj,fee.symm,gt,?_⟩
    · rw [last] at top
      exact (Ioo_subset_Ioo (congrArg Prod.fst key).le top).trans (old_negative hist prior mem)
    · rcases stop with ⟨e,h,eq⟩|⟨m',m₀,bot,bnd⟩
      · rw [eq]
        rcases h with same|hit
        · rw [same]
        · obtain ⟨_,_,lt',_⟩ := tile.restrictions _ hit
          exact lt'.le
      · obtain ⟨_,_,_,_,_,_,_,_,lt,_⟩ := left_pair fr m₀ bot bnd cv
        exact lt.le.trans fr.width.le

end Spine
end DCH.Merger.ReversePatch
