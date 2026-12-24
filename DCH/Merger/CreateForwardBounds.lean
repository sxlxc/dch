module

public import DCH.Merger.CreateWindowOutside
public import DCH.Merger.CreateForwardInstall
import Mathlib.Tactic

/-! When an old extent meets an endpoint of the forward window, local conservativeness puts that endpoint in the forward zone. A non-splitting limit there must be marked. -/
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

theorem Sites.stop_mark (s : Sites tab p q) : q.toRight∈s.markerSet :=
  Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr s.last_record,q.exit_mem.2⟩

theorem Sites.fence (s : Sites tab p q) {x : ℝ}
    (h : x∈Icc p.toLeft.1 q.toRight.1) (zone : x∈forwardZone S T H)
    (unsplit : ∀m∈s.markerGaps,x∉m.slab) :
    MarkedColumn s.markerSet x := by
  rcases h.1.eq_or_lt with eq|lt
  · exact ⟨_,s.first_mark,eq⟩
  rcases h.2.eq_or_lt with eq|gt
  · exact ⟨_,s.stop_mark,eq.symm⟩
  exact (s.schedule.covers x ⟨lt,gt⟩ zone).resolve_right fun ⟨m,mm,hit⟩ => unsplit m mm hit

theorem extent_zone {x : ℝ} {k : Shortcut} (span_ : InnerSpan (UpperChain S) x)
    (safe : k.Local (upperClosure S) (upperClosure T))
    (cuts : ∀g∈H,g.Local (upperClosure S) (upperClosure T))
    (inside : x∈k.extent (upperClosure T)) : x∈forwardZone S T H := by
  let z := (x,roof (UpperChain S) x)
  obtain ⟨⟨m,mm,lo⟩,⟨n,mn,hi⟩⟩ := span_
  have here : z∈upperClosure S :=
    closure_iff_roof.mpr ⟨⟨⟨m,mm,lo.le⟩,⟨n,mn,hi.le⟩⟩,le_rfl⟩
  have under : z.2≤k.height x := by
    rcases safe z here (x,k.height x) inside rfl le_rfl with h|h
    · exact h.le
    · exact h.1
  obtain ⟨u,le,mem⟩ := inside
  have hv := (clipped_classification cuts here).1.mpr ⟨u,under.trans le,mem⟩
  rw [←discretize_exact] at hv
  exact (closure_iff_roof.mp hv).2

theorem FringeInput.limits (h : FringeInput part prior v l r' T) (patch : ArchivePatch part after_ n)
    {x : ℝ} (pos : x∈Icc a_ b_) (limit : x=a_ ∨ x=b_) (zone : x∈forwardZone S T H) :
    MarkedColumn patch.markers x := by
  have trim := h.trim patch
  obtain ⟨m,mm,eq⟩ := patch.window.live.fence (Icc_subset_Icc trim.left trim.right pos) zone
    (fun g mg => limit.elim (fun e => e.symm ▸ trim.first g mg) (fun e => e.symm ▸ trim.last g mg))
  exact ⟨m,Finset.mem_filter.mpr ⟨mm,eq.symm ▸ pos⟩,eq⟩

theorem FringeInput.protected_limits (h : FringeInput part prior v l r' T) (patch : ArchivePatch part after_ n)
    (active : ∀k∈retained,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) :
    Protected T retained patch.markers a_ ∧ Protected T retained patch.markers b_ := by
  have one {x} (hpos : x∈Icc a_ b_) (border : x=a_ ∨ x=b_) : Protected T retained patch.markers x := by
    intro k mk hit
    have span_ := h.domain x (Icc_subset_Icc (owner_before false i) (neg_le_neg_iff.mp (owner_before true j)) hpos)
    exact h.limits patch hpos border (extent_zone span_.1 (active _ mk).2
      (fun g mg => (h.cuts g mg).shrink Subset.rfl h.shrink) hit)
  have le := (h.trim patch).mid
  exact ⟨one ⟨le_rfl,le⟩ (.inl rfl),one ⟨le,le_rfl⟩ (.inr rfl)⟩

end Historical

end DCH.Merger
