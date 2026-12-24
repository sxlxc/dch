module

public import DCH.Merger.ReverseJobAnchor
import Mathlib.Tactic

/-! The deleted point is exposed and cannot be selected on the reverse side. All other selected origins survive. Away from the two edited anchors both old exit coordinates are retained. -/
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

theorem live_origin (fr : FringeInput part prior v l r' T)
    (shown : v.old∈upperVertices (S∪V : Finset Point)) (i : C) : i.origin∈T := by
  have found := upperVertices_subset _ i.rays.vertex
  refine fr.edit.keeps_input found ?_
  intro eq
  have ne : v.old∉S := fun mem => Finset.disjoint_left.mp fr.oldDis (eq.symm ▸ mem) found
  have sub : S⊆(S∪V).erase v.old :=
    fun p mp => Finset.mem_erase.mpr ⟨fun same => ne (same ▸ mp),Finset.mem_union_left _ mp⟩
  have inside : i.origin∈upperClosure S := (mem_clippedRegion.mp (interior_subset i.inside)).1
  exact ((upperVertex_iff_erase (upperVertices_subset _ shown)).mp shown)
    (upperClosure_mono sub (eq ▸ inside))

def Keeps (prior : Opposite (K:=K) source hist.bands) (rev : Opposite (K:=K) tab ss.bands) :=
  ∀c∈prior.selections,c.origin∈T ∧ c.origin∈rev.selections.image PointCertificate.origin

theorem preserved (yes : Supplied phase v prior tab js) (fr : FringeInput part prior v l r' T)
    (model : phaseModel) (kept : Keeps prior rev)
    {a : Point} (mem : a∈MarkerGap.selectedMarkers prior.selections) (off : Avoids js a.1) :
    a∈MarkerGap.selectedMarkers rev.selections := by
  have pair (c : C) (mc : c∈prior.selections) (pos : a.1∈Icc c.left.1 c.right.1) :
      c.left∈rev.selections.image PointCertificate.left ∧ c.right∈rev.selections.image PointCertificate.right := by
    obtain ⟨live,named⟩ := kept c mc
    obtain ⟨y,my,eq⟩ := Finset.mem_image.mp named
    have out : c.origin.1<l.1 ∨ r'.1<c.origin.1 := by
      by_contra! stay
      have ml := lt_of_le_of_ne stay.1 (fun eq => left_anchor yes fr model mc eq.symm pos off)
      have mr := lt_of_le_of_ne stay.2 (fun eq => right_anchor yes fr model mc eq pos off)
      exact SpliceView.Valid.old_middle_absent fr.edit fr.left fr.right c.rays.vertex ⟨ml,mr⟩ live
    obtain ⟨lo,hi⟩ := exterior (a:=.selected c) (b:=.selected y) fr eq out
    exact ⟨Finset.mem_image.mpr ⟨y,my,lo⟩,Finset.mem_image.mpr ⟨y,my,hi⟩⟩
  rcases Finset.mem_union.mp mem with left|right
  · obtain ⟨c,mc,eq⟩ := Finset.mem_image.mp left
    have p := pair c mc (eq ▸ ⟨le_rfl,c.origin_mem.1.trans c.origin_mem.2⟩)
    exact Finset.mem_union_left _ (eq ▸ p.1)
  obtain ⟨c,mc,eq⟩ := Finset.mem_image.mp right
  have p := pair c mc (eq ▸ ⟨c.origin_mem.1.trans c.origin_mem.2,le_rfl⟩)
  exact Finset.mem_union_right _ (eq ▸ p.2)

end ReverseJobs

end DCH.Merger
