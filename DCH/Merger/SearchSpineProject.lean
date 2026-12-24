module

public import DCH.Merger.SearchSpineStep
public import DCH.Merger.SearchSpineErase
import Mathlib.Tactic

/-! The extended execution projects to the very SecondCall used in the original dual run. -/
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

open PointerMachine
variable {src : PacketStream PhaseRef} {fee : ℕ}
variable {g h : Links.Store} {ll rr : Links.Ref}

theorem Update.erase (run : Update patch v prior back tab read fetch blocks src fee g ll rr h t) :
    SecondCall v i₀.point j₀.point prior.blocks read tab fetch back src blocks fee := by
  obtain ⟨core,ticks,estimate,emitted,work,scan,act,bill,_⟩ := run
  exact ⟨core,ticks,_,scan,⟨estimate,act.erase,rfl⟩,bill⟩

end Spine
end DCH.Merger.ReversePatch
