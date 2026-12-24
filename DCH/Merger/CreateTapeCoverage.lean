module

public import DCH.Merger.CreateTapeInterior
public import DCH.Merger.CreateForwardBounds
public import DCH.Merger.CreateChangeSpacing
import Mathlib.Tactic

/-! The forward and reverse schedules see every cut input required by the compressed row builder. Reverse jobs use their bounding markers, including the margin jobs at old crossings. -/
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

theorem FringeInput.tape_cover (h : FringeInput part prior v l r' T)
    (active : ∀k∈retained,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) :
    CoversCuts T retained a_ b_ (forwardZone S T H) := by
  intro z vz pos k mk strict
  have span_ := h.domain z.1 (Icc_subset_Icc (owner_before false i) (neg_le_neg_iff.mp (owner_before true j))
    (Ioo_subset_Icc_self pos))
  obtain ⟨u,le,mem⟩ := vz.1
  exact extent_zone span_.1 (active _ mk).2 (fun g mg => (h.cuts g mg).shrink Subset.rfl h.shrink)
    ⟨u,strict.le.trans le,mem⟩

theorem reverse_cover (active : ∀k∈K,k.effective S ∧ k.Local (upperClosure T) (upperClosure S))
    (span_ : ∀x∈Ioo a b,Spans (UpperChain (discretize T H)) x) :
    CoversCuts S K a b (reverseZone S T H) := by
  intro z vz pos k mk strict
  let u : Point := (z.1,roof (UpperChain U) z.1)
  have top : u∈upperClosure U := closure_iff_roof.mpr ⟨span_ _ pos,le_rfl⟩
  rw [discretize_exact] at top
  have low : u.2≤k.height z.1 := by
    rcases (active _ mk).2 u top.1 z vz.1 rfl strict.le with h|h
    · exact h.le
    · exact h.1
  exact (low.trans_lt strict).trans_eq (RoofSite.vertex_height vz)

theorem Sites.tape_cover {s : Sites tab p q} {source : CandidateTable T} (back : Opposite (K:=K) source s.bands)
    (active : ∀k∈K,k.effective S ∧ k.Local (upperClosure T) (upperClosure S))
    {job : Job} (ok : job.Valid T S K (fields back.selections back.crossings) (reverseZone S T H)) :
    CoversCuts S K job.lo job.hi (reverseZone S T H) := by
  obtain ⟨⟨u,mu,lo⟩,⟨w,mw,hi⟩⟩ := ok.ends
  rw [←back.marker_fields] at mu mw
  have plan := s.reverse_schedule back
  apply reverse_cover active
  intro x inside
  exact span_between (endpoint_mem p) (endpoint_mem q)
    ⟨((plan.bounded u mu).1.trans_eq lo).trans inside.1.le,inside.2.le.trans (hi.symm.trans_le (plan.bounded w mw).2)⟩

end Historical

end DCH.Merger
