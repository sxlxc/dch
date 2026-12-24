module

public import DCH.Merger.SearchSpineTables
public import DCH.Merger.ExchangeBoundary
public import DCH.Merger.ForwardSearchBlank
public import DCH.Merger.BlankReverse
public import DCH.Merger.SearchSpineMount
import Mathlib.Tactic

/-! A blank edit makes no attachment writes on either list.
Locality of shortcuts preserves the interior test on the stationary
list even at equalities. -/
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

variable {d : Point} {old : List CutGuard} {book : PinTables}

theorem blank_zone (edit : SourceFace.Blank v V T H old l r')
    (bound : Exchange.Braced a₀ b₀ K)
    (mem : d∈ClippedChain S K) (pos : d.1∈Icc a₀.point.1 b₀.point.1)
    (zone : d.1∈forwardZone T S K) : d.1∈forwardZone V S K := by
  obtain ⟨e,f,_,_,rfl,rfl,w,_⟩ := bound
  change roof (UpperChain V) d.1≤roof (UpperChain (discretize S K)) d.1
  apply le_of_not_gt
  intro above
  have top := clipped_top mem
  have inside : d∈interior (upperClosure V) :=
    interior_iff_roof.mpr ⟨(w.domains _ pos).2,top.trans_lt above⟩
  have active := (clipped_classification w.front (mem_clippedRegion.mp mem.1).1).2.mpr inside
  rw [←edit.clipped] at active
  have lower := interior_mono (show clippedRegion (upperClosure T) H ⊆ upperClosure T from
    fun _ h => (mem_clippedRegion.mp h).1) active
  exact ((interior_iff_roof.mp lower).2).not_ge (zone.trans_eq top.symm)

theorem Anchored.blank (priorFields : Anchored hist prior book)
    {edit : SourceFace.Blank v V T H old l r'}
    {now : Opposite (K:=K) tab (edit.sites hist).bands}
    (bound : Exchange.Braced a₀ b₀ K) (unchanged : edit.SameBack prior now) :
    Anchored (edit.sites hist) now book := by
  intro xs cv
  have line := cv.1
  rw [edit.point,edit.point] at line ⊢
  have perm := cv.2
  rw [edit.slots,held,same unchanged.searches] at perm
  have fields := priorFields xs ⟨line,perm⟩
  constructor
  · intro z m pos zone
    rw [edit.chain] at m
    unfold forwardZone at zone
    rw [edit.discretized] at zone
    exact fields.front _ m pos zone
  · intro z m pos zone
    exact fields.back _ m pos (blank_zone edit bound m pos zone)

end Spine
end DCH.Merger.ReversePatch
