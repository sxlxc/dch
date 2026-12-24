module

public import DCH.Merger.MarkerSchedule
public import DCH.Merger.StreakSpacing
public import DCH.Merger.RenewedSpacing
import Mathlib.Tactic

/-! Renewal over the changing polarity. Five unmarked consecutive columns inside the polarity would all lie in a single repaired gap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay MarkerGap
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

theorem MarkerSchedule.middle (plan : MarkerSchedule Z a b E gs)
    {x y z : ℝ} (lt : x<y) (gt : y<z) (inside : y∈Z)
    (l : ∃p∈E,p.1≤x) (r : ∃p∈E,z≤p.1)
    (empty : ¬∃p∈E,p.1∈Icc x z) : ∃m∈gs,m.lo.1<x ∧ z<m.hi.1 := by
  obtain ⟨p,mp,pp⟩ := l
  obtain ⟨q,mq,qq⟩ := r
  have lo := (plan.bounded _ mp).1.trans pp
  have hi := qq.trans (plan.bounded _ mq).2
  rcases plan.covers y ⟨lo.trans_lt lt,gt.trans_le hi⟩ inside with ⟨u,mu,eq⟩|⟨m,mm,lower,upper⟩
  · exact (empty ⟨u,mu,eq ▸ ⟨lt.le,gt.le⟩⟩).elim
  · exact ⟨m,mm,lt_of_not_ge (fun h => empty ⟨_,(plan.ends _ mm).1,h,lower.le.trans gt.le⟩),
      lt_of_not_ge (fun h => empty ⟨_,(plan.ends _ mm).2,lt.le.trans upper.le,h⟩)⟩

theorem MarkerSchedule.spacing (plan : MarkerSchedule Z a b E gs)
    (apart : (renewed gs.toFinset E : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    SpliceView.SpacedOn T (renewed gs.toFinset E) E Z := by
  intro l vl u vu v vv w vw r vr lu uv vw_ wr domain before after_
  by_contra miss
  have lt := lu.trans uv
  have gt := vw_.trans wr
  obtain ⟨m,mm,lo,hi⟩ := plan.middle lt gt (domain ⟨lt.le,gt.le⟩) before after_ miss
  exact renewed_gap_spacing (List.mem_toFinset.mpr mm) apart (plan.clear _ mm)
    vl vu vv vw vr lu uv vw_ wr ⟨lo,hi⟩

theorem MarkerSchedule.refresh (plan : MarkerSchedule Z a b E gs)
    (old : ∀k∈H,k.effective T ∧ k.Local (upperClosure S) (upperClosure T))
    (separate : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) :
    let K := renewed gs.toFinset E
    (∀k∈K,k.effective T ∧ k.Local (upperClosure S) (upperClosure T)) ∧
    (K : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) ∧
    (∀q∈E,q∈frontier (clippedRegion (upperClosure T) H) → q∈frontier (clippedRegion (upperClosure T) K)) ∧
    SpliceView.SpacedOn T K E Z := by
  have clear (m) (h : m∈gs.toFinset) := plan.clear m (List.mem_toFinset.mp h)
  obtain ⟨cuts,sep⟩ := renewed_valid gs.toFinset E old separate (disjoint_of_ordered plan.sorted) clear
  exact ⟨cuts,sep,fun _ m => renewed_frontier _ _ clear m,plan.spacing sep⟩

end DCH.Merger
