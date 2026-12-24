module

public import DCH.Merger.ReverseJobFrame
public import DCH.Merger.CreateRetainVolume
import Mathlib.Tactic

/-! The same list patches update all extent links. The result preserves the selected exits and equality contacts of the reverse archive. -/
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

theorem Run.ready (run : Run phase v prior rev blocks old edge links sweep N)
    (fr : FringeInput part prior v l r' T) (model : model_) (kept : Keeps prior rev)
    (low : u.point=a₀.point) (high : w.point=b₀.point) :
    let result := (sweep.call edge links).ret
    ∃next, Applied old result.1 next ∧
      ReadyCuts T S K N (MR) region next result.2 := by
  obtain ⟨next,applied,store⟩ := run.installed.store
  exact ⟨next,applied,⟨fun k mk => (fr.rev k mk).shrink fr.shrink Set.Subset.rfl,
    store.active,store.index.separate,run.installed.contacts⟩,store.index,store.inc,
    run.spacing fr model kept low high⟩

theorem reverse_spacing {F : Finset Point} {P : Finset Shortcut}
    (adjusted : Preserves S T H P F) (old : SpliceView.SpacedOn S N (MR) region) :
    SpliceView.SpacedOn S N (MR) (reverseZone S T P) := by
  intro a ma b mb c mc d md e me ab bc cd de below left right
  refine old _ ma _ mb _ mc _ md _ me ab bc cd de ?_ left right
  have loc : ∀z∈(MR),z.1∈Icc u.point.1 w.point.1 := by
    rw [←rev.marker_fields]
    exact (ss.reverse_schedule rev).bounded
  obtain ⟨g,mg,gx⟩ := left
  obtain ⟨h,mh,hx⟩ := right
  intro x p
  have pos := Icc_subset_Icc ((loc _ mg).1.trans gx) (hx.trans (loc _ mh).2) p
  have eq := adjusted.zone
    (span_between (Preserves.inner u) (Preserves.inner w) pos)
    (span_between (endpoint_mem u) (endpoint_mem w) pos)
  change roof (UpperChain (discretize T H)) x<roof (UpperChain S) x
  have neg : roof (UpperChain (discretize T P)) x<roof (UpperChain S) x := below p
  exact lt_of_not_ge fun h => neg.not_ge (eq.mpr h)

end ReverseJobs

end DCH.Merger
