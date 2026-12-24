module

public import DCH.Merger.SearchSpineCache
public import DCH.Merger.SearchSpineBlank
public import DCH.Merger.Machine.LostEqualityStableEdge
import Mathlib.Tactic

/-! A blank replacement modifies no facing source edge. The contact tables and the direction bits are retained without a walk. -/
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

open ReverseWing Links
variable {g h : Store} {l r' : Ref} {k : Cut} {src : PacketStream PhaseRef} {fee : ℕ}
variable {bits : SideBits} {d left right : Bool}

variable {lo hi : Point}
open ReverseJobs

theorem Cached.blank {cache : Cache} {old : List CutGuard}
    (ok : Cached d g cache hist prior)
    {edit : SourceFace.Blank v V T H old lo hi}
    {now : Opposite (K:=K) tab (edit.sites hist).bands}
    (cuts : ∀k∈H,k.Local (upperClosure S) (upperClosure V))
    (unchanged : edit.SameBack prior now) :
    Cached d g cache (edit.sites hist) now := by
  have seen := ok.stored
  constructor
  · have pts : crossingPoints (edit.sites hist)=crossingPoints hist := by
      simp only [crossingPoints,edit.records,List.filterMap_cons,List.filterMap_map,
        Function.comp_def,edit.key]
    rw [pts,edit.point]
    intro z m
    obtain ⟨⟨l,r,data,edge,span⟩,other⟩ := ok.paired _ m
    obtain ⟨e,rfl⟩ := crossing_point m
    have out := edit.no_equal cuts e
    exact ⟨⟨l,r,data,EqualityIndex.outside_edge edit.valid edit.left edit.right edge span
      ((lt_or_ge e.point.1 lo.1).imp_right (fun low => lt_of_not_ge fun high => out ⟨low,high⟩)),span⟩,other⟩
  · constructor <;> simp only [edit.slots,held,ReversePatch.same unchanged.searches] <;>
      first | exact seen.divides | exact seen.moving | exact seen.fixed | exact seen.one | exact seen.two

end Spine
end DCH.Merger.ReversePatch
