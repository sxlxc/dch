module

public import DCH.Merger.ReversePatchCarry
import Mathlib.Tactic

/-! The same archive patch used by the first-phase station writes and the same second-pass trace supply both changed ranges. No traversal of an exterior thread is included in the rewrite. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish CreateShortcuts Cslib.Algorithms.Lean
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace ReversePatch
open ReverseJobs ReverseWing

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
variable {a₀ b₀ i₀ j₀ : SiteEnd S V H} {hist : Sites table a₀ b₀} {part : hist.Local i₀ j₀}
  {prior : Opposite (K:=K) source hist.bands} {written : ℕ} {patch : ArchivePatch part ss written}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}

theorem forward_change (patch : ArchivePatch part ss written) :
    Change hist.slots ss.slots patch.window.live.records.length := by
  let old := patch.old.localPart
  refine ⟨⟨old.before.slots,old.live.slots,patch.window.live.slots,old.after.slots⟩,
    ?_,?_,patch.window.live.slots_le⟩
  · exact (congrArg Sites.slots old.same).trans (by rw [Sites.slots_append,Sites.slots_append]; rfl)
  · exact (congrArg Sites.slots patch.window.same).trans (by
      rw [Sites.slots_append,Sites.slots_append,patch.prefixSlots,patch.suffixSlots]; rfl)

theorem step {a : Twin} (initial : a.Valid hist prior)
    (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks) :
    ∃b time n,Update a b hist prior ss rev patch.window.live.records.length n time ∧ b.Valid ss rev ∧
      time+reserve ss rev≤reserve hist prior+25*patch.window.live.records.length+
        11650*phaseWork+4475*v.fresh.length+2142772 :=
  update_pass initial (forward_change patch) pass

end ReversePatch
end DCH.Merger
