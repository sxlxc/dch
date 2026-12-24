module

public import DCH.Merger.ReversePatchMargins
public import DCH.Merger.Machine.ReverseCoreCall
import Mathlib.Tactic

/-! Obtain the changed reverse records and a bound on their number directly from a completed phase-II call. -/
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
  {prior : Opposite (K:=K) source hist.bands} {count : ℕ} {patch : ArchivePatch part ss count}
  {arr : ColumnArray (UpperChain (discretize T H))} {phaseWork : ℕ}
  {back : ColumnArray (UpperChain T)} {fetch : ReadCross} {phase : PhaseStream patch arr phaseWork}

theorem core_size {a b : ColumnArray (UpperChain T)} {ps}
    (run : ProcessCore K S tab fetch a ps b blocks time) :
    (flat blocks).length≤time := by
  induction run with
  | done => exact Nat.zero_le _
  | forward _ _ _ ih => omega
  | reverse l r a x y left right cur prev next b scan more ih =>
    have bill := fit (segment scan)
    rw [flat_cons,List.length_append]
    omega

theorem writes (pass : VisitedSecond phase v prior back tab read fetch blocks rev.blocks) :
    ∃n,Change (flat prior.blocks) (flat rev.blocks) n ∧
      n+58*columnPotential S T≤466*phaseWork+58*columnPotential S V+179*v.fresh.length+85710 := by
  obtain ⟨encode,inner,last_,lookup,steps,ticks,estimate,_,scan,ends,frame,cost⟩ := pass
  have innerCost := core_size scan
  have update := margins (layout hist prior) part.live.order ends frame.restored
  exact ⟨ticks+estimate,update.widen (by omega),cost⟩

end ReversePatch
end DCH.Merger
