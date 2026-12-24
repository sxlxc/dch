module

public import DCH.Merger.CreateForwardTransfer
import Mathlib.Tactic

/-! Full forward certificate geometry on the actual extent list and endpoint fields left by the costed operation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical
variable {V : Finset Point} {K : Finset Shortcut} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=K) oldTab all_.bands}
local notation "Old" => SiteEnd S V H

open CreateShortcuts
variable {after_ : Sites tab p q} {n : ℕ} {retained : Finset Shortcut}
local notation "a_" => Prod.fst (SiteEnd.toRight i)
local notation "b_" => Prod.fst (SiteEnd.toLeft j)
local notation "U" => discretize T H

variable {patch : ArchivePatch part after_ n}
local notation "pre_" => Prod.fst (SiteEnd.toRight (Expanded.low (ArchivePatch.old patch)))
local notation "post_" => Prod.fst (SiteEnd.toLeft (Expanded.high (ArchivePatch.old patch)))

variable {N : Finset Shortcut}
local notation "U'" => discretize T N
local notation "region_" => clippedRegion (upperClosure T) H
local notation "diff_" => Changes T retained N a_ b_

/-- A change of the outer clipped chain can re-use the entire certificate
when it preserves the selected ray ends and all equalities. -/
structure Preserves (S T : Finset Point) (H N : Finset Shortcut) (E : Finset Point) : Prop where
  prior : ∀k∈H,k.Local (upperClosure S) (upperClosure T)
  active : ∀k∈N,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)
  apart : (N : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))
  contacts : ∀p∈E,p∈frontier (clippedRegion (upperClosure T) H) →
    p∈frontier (clippedRegion (upperClosure T) N)

structure ReadyCuts (S T : Finset Point) (H N : Finset Shortcut) (E : Finset Point) (zone : Set ℝ)
    (rows : List CutGuard) (edge : Fields) : Prop extends Preserves S T H N E where
  index : Extents T N rows
  incidences : Incidences rows edge
  spacing : SpliceView.SpacedOn T N E zone

variable {old : List CutGuard} {out : LinkResult}

theorem ArchivePatch.Installed.global (h : FringeInput part prior v l r' T)
    (bracket : patch.Brackets l r') {eq : clippedRegion (upperClosure T) retained=region_}
    (run : patch.Installed eq old out)
    (index : Extents T retained old)
    (active : ∀k∈retained,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) :
    ∃left middle right,Placed (forwardZone S T H) patch.markers (patch.runGaps eq)
      a_ b_ old left middle right out ∧
      let family := wings left right ∪ out.1.1.family
      Changes T retained family a_ b_ ∧
      ReadyCuts S T H family (fields after_.certs after_.equalities) (forwardZone S T family)
        (left++out.1.2++right) out.2 := by
  obtain ⟨left,middle,right,result⟩ := run
  have plan := (h.forward_plan patch).retain eq
  obtain ⟨low,high⟩ := h.protected_limits patch active
  have d := result.installed.changes result.window plan (result.split ▸ index) low high
  have keep := result.installed.all_contacts d (h.guarded bracket).1
  refine ⟨left,middle,right,result,d,?_⟩
  rw [←after_.marker_fields]
  refine ⟨⟨fun k mk => (h.cuts k mk).shrink Subset.rfl h.shrink,result.installed.active,
    result.installed.separate,?_⟩,result.installed.index,result.incidences,?_⟩
  · rw [←eq]
    exact keep
  exact h.entire bracket eq d result.window result.installed rfl

end Historical

end DCH.Merger
