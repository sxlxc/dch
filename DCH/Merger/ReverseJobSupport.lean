module

public import DCH.Merger.ReverseJobReady
public import DCH.Merger.ReestablishArchiveIndexes
import Mathlib.Tactic

/-! Each reverse marker is supported by a band of positive width. Conversely, each strict reverse column belongs to a band with both crossing records stored. -/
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

theorem supported (ss : Sites table u w) (rev : Opposite (K:=K) tab ss.bands)
    {z : Point} (mem : z∈endMarks rev.ends) :
    ∃a b : ℝ,u.point.1≤a ∧ b≤w.point.1 ∧ a<b ∧ z.1∈Icc a b ∧ Ioo a b⊆region := by
  induction ss with
  | done =>
    cases rev
    simp [Opposite.ends,endMarks] at mem
  | @step i j k c tail ih =>
    have step : i.point.1≤j.point.1 := c.width.le
    cases c with
    | forward =>
      cases rev with
      | forward _ _ more =>
        obtain ⟨a,b,lo,rest⟩ := ih more mem
        exact ⟨a,b,step.trans lo,rest⟩
    | reverse e f width neg =>
      cases rev with
      | reverse _ _ a b lo hi cells more =>
        simp only [Opposite.ends,cells.full_names,endMarks_union] at mem
        rcases Finset.mem_union.mp mem with first|last
        · have rng := (cells.schedule (Z:=∅)).bounded _ first
          simp only [SiteEnd.toLeft,SiteEnd.toRight,lo,hi] at rng
          exact ⟨_,_,le_rfl,tail.order,width,rng,fun x m => neg x m⟩
        obtain ⟨a,b,left,rest⟩ := ih more last
        exact ⟨a,b,step.trans left,rest⟩

variable (ss rev) in
theorem flanked
    (pos : x∈Icc u.point.1 w.point.1) (neg : x∈region) :
    ∃e f : X,u.point.1≤e.point.1 ∧ f.point.1≤w.point.1 ∧ x∈Ioo e.point.1 f.point.1 ∧
      e.point∈(MR) ∧ f.point∈(MR) := by
  obtain ⟨e,f,hit,_,_,inside,_⟩ := ss.negative_band pos neg
  obtain ⟨a,b,_,lo,hi,ma,mb,_⟩ := rev.lookup_named _ _ hit
  obtain ⟨_,first,_,last⟩ := ss.tiling.restrictions _ hit
  exact ⟨e,f,first,last,inside,
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,(rev.crossing_iff _).mpr ma,lo⟩),
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,(rev.crossing_iff _).mpr mb,hi⟩)⟩

end ReverseJobs

end DCH.Merger
