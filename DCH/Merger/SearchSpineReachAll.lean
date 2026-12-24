module

public import DCH.Merger.SearchSpineReach
import Mathlib.Tactic

/-! The reach property follows from all five branches of the
second phase, including the single job spanning both open ends. -/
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

theorem joined_reach {k : HeldSegment S K source}
    (width : i.1<j.1) (left : inward v false i=true) (right : inward v true j=true)
    (low : m.b.point=i) (high : k.a.point=j) (run : DoubleRead v read m k side n)
    (mem : b₁∈side) : Reaches v i j b₁ := by
  cases run with
  | @join a b c f _ _ _ _ start stop before after _ _ _ _ _ _ _ _ one two =>
    obtain rfl := List.mem_singleton.mp mem
    have lo : i.1≤stop.point.1 := by
      rw [two]
      exact width.le.trans ((congrArg Prod.fst high.symm).trans_le after.order)
    have hi : start.point.1≤j.1 := by
      rw [one]
      exact before.order.trans ((congrArg Prod.fst low).trans_le width.le)
    exact ⟨lo,hi,fun _ => left,fun _ => right⟩

theorem all_reach (tile : SiteBand.Tiling (discretize T H) i.1 j.1 stream)
    (width : i.1<j.1) (inside : ∀b∈core,Reaches v i j b)
    (run : MarginRun v read i j was stream core blocks n)
    (mem : b₁∈blocks) : Reaches v i j b₁ := by
  cases run with
  | closed => exact inside _ mem
  | left _ on _ _ _ hit ran =>
    rcases List.mem_append.mp mem with before|mid
    · exact left_reach tile width on hit ran before
    · exact inside _ mid
  | right _ _ on _ _ hit ran =>
    rcases List.mem_append.mp mem with mid|after
    · exact inside _ mid
    · exact right_reach tile width on hit ran after
  | both _ low high _ _ _ _ f g first last =>
    simp only [List.mem_append] at mem
    rcases mem with before|mid|after
    · exact left_reach tile width low f first before
    · exact inside _ mid
    · exact right_reach tile width high g last after
  | joined low high _ _ one two _ run =>
    exact joined_reach width low high one two run mem

theorem reached (fr : FringeInput part prior v l r' T)
    (model : RoofSite S T (discretize T H) H a₀.point.1 b₀.point.1)
    (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks) :
    ∀b∈blocks,Reaches v i₀.point j₀.point b := by
  obtain ⟨_,core,_,_,_,_,_,_,_,ends,_,_⟩ := pass
  have tile := (SiteBand.fuse_correct phase.tiling (model.restrict part.before.order part.after.order)).tiling
  exact fun _ mem => all_reach tile fr.width (fun _ h => closed_reach tile core h) ends mem

end Spine
end DCH.Merger.ReversePatch
