module

public import DCH.Merger.SpliceReverseWindows
import Mathlib.Tactic

/-! Relate all second-phase geometric scans to a real packet. On an
interior edit with forward-polarity wings, the unclipped updated-source
columns lie in the packet and its guards. The old reverse markers and
exposed input phase decreases pay for the opposite clipped columns. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "Prior" => discretize V G
local notation "U" => discretize T G
local notation "D" => discretize S K
local notation "C" => PointCertificate V S K

theorem patch_member {v : SpliceView} (edit : v.Valid V T) {l r z : Point} (left : v.leftEnd=some l)
    (right : v.rightEnd=some r) (mem : z∈UpperChain T) (inside : z.1∈Icc l.1 r.1) : z∈v.patch := by
  have order := upperChain_increasing T
  rw [edit.new_patch] at order mem
  have lv : l∈v.patch := by simp [SpliceView.patch,left]
  have rv : r∈v.patch := by simp [SpliceView.patch,right]
  obtain ⟨first,_,after⟩ := List.pairwise_append.mp order
  obtain ⟨_,_,before⟩ := List.pairwise_append.mp first
  rcases List.mem_append.mp mem with h|h
  · rcases List.mem_append.mp h with prior|mid
    · exact ((before z prior l lv).not_ge inside.1).elim
    · exact mid
  · exact ((after r (List.mem_append_right _ rv) z h).not_ge inside.2).elim

theorem reversed_packet {a b : ℝ} {F : List (SiteBand S T G)} (tile : SiteBand.Tiling U a b F)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (wings : Wings v S V G a b) (oldSpan : ∀ x∈Icc a b, Spans (UpperChain Prior) x) :
    (F.map (SiteBand.reverseColumns (UpperChain T))).sum ≤ v.fresh.length+2 := by
  rw [Tiling_columns tile,List.countP_eq_length_filter]
  have nd := (upperChain_increasing T).imp (fun h eq => h.ne (congrArg Prod.fst eq))
  apply (SpliceView.list_size (nd.filter _) (ys:=v.patch) ?_).trans v.patch_length
  intro z hz
  obtain ⟨mem,yes⟩ := List.mem_filter.mp hz
  obtain ⟨band,hit,inside⟩ := of_decide_eq_true yes
  have loc := confined tile edit wings oldSpan band hit z.1 inside
  exact patch_member edit left right mem ⟨le_of_not_gt (fun h => loc (.inl ⟨l,left,h⟩)),
    le_of_not_gt (fun h => loc (.inr ⟨r,right,h⟩))⟩

theorem old_columns_le {a b : ℝ} {F : List (SiteBand S T G)} (tile : SiteBand.Tiling U a b F) :
    (F.map (reverseOutside (UpperChain D) V)).sum ≤ formerlyOutside (UpperChain D) V a b := by
  induction tile with
  | nil => simp
  | @cons b r F sound width rest ih =>
    have head : reverseOutside (UpperChain D) V b≤formerlyOutside (UpperChain D) V b.lo b.hi := by cases b <;> simp [reverseOutside,SiteBand.lo,SiteBand.hi]
    have split := outside_mono (UpperChain D) V width.le rest.span
    simp only [List.map_cons,List.sum_cons]; omega

private theorem sublist_sum {α : Type*} {xs ys : List α} (sub : xs.Sublist ys) (f : α → ℕ) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction sub with
  | slnil => rfl
  | cons x h ih => simp; omega
  | cons_cons x h ih => simp; omega

theorem second_sublist {p q : Old} (sites : Sites table p q) {F : List (SiteBand S T G)}
    (tile : SiteBand.Tiling U p.point.1 q.point.1 F) {v : SpliceView} (edit : v.Valid V T)
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r) (wings : Wings v S V G p.point.1 q.point.1)
    (E : Finset Point) (Q : Finset C) (spacing : SpliceView.SpacedOn S K E (reverseZone S V G))
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (forward : RoofSite S T U G p.point.1 q.point.1) (reverse : RoofSite T S D K p.point.1 q.point.1)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (span : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x) (old new : Finset Point) (csp : ℕ)
    {core : List (SiteBand S T G)} (sub : core.Sublist F) {tab : CandidateTable T} {arr last out lookup} (run : StoredSecond (K:=K) (sharpWindows T D) tab arr core last out lookup) :
    ∃ effort, SecondCosts (sharpWindows T D) run effort ∧
      effort ≤ 44*v.fresh.length+188+10*sites.cuts.length+19*F.length+
        2*intervalWeight S (phaseDrop S V T old new csp) p.point.1 q.point.1 := by
  obtain ⟨effort,done,budget⟩ := run.full_cost (fun b hb =>
    let ⟨_,lo,_,hi⟩ := tile.restrictions b (sub.subset hb); reverse.restrict lo hi)
  have rows := reversed_packet tile edit left right wings (fun _ x => span_between (endpoint_mem p) (endpoint_mem q) x)
  have scan := second_reserve tile forward reverse cuts revCuts oldCuts span old new csp
  have prior := old_columns_le (K:=K) (V:=V) tile
  have before := sites.old_columns spacing marks gp dis
  have ten := sites.ten_markers edit left right wings Q apart E belongs
  have lo := sublist_sum sub (SiteBand.reverseColumns (UpperChain D))
  have hi := sublist_sum sub (SiteBand.reverseColumns (UpperChain T))
  have size := sub.length_le
  exact ⟨effort,done,by omega⟩

theorem second_packet {p q : Old} (sites : Sites table p q) {F : List (SiteBand S T G)}
    (tile : SiteBand.Tiling U p.point.1 q.point.1 F) {v : SpliceView} (edit : v.Valid V T)
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r) (wings : Wings v S V G p.point.1 q.point.1)
    (E : Finset Point) (Q : Finset C) (spacing : SpliceView.SpacedOn S K E (reverseZone S V G))
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (forward : RoofSite S T U G p.point.1 q.point.1) (reverse : RoofSite T S D K p.point.1 q.point.1)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (span : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x) (old new : Finset Point) (csp : ℕ)
    {tab : CandidateTable T} {arr last out lookup} (run : StoredSecond (K:=K) (sharpWindows T D) tab arr F last out lookup) :
    ∃ effort, SecondCosts (sharpWindows T D) run effort ∧
      effort ≤ 44*v.fresh.length+188+10*sites.cuts.length+19*F.length+
        2*intervalWeight S (phaseDrop S V T old new csp) p.point.1 q.point.1 := by
  exact second_sublist sites tile edit left right wings E Q spacing apart marks belongs gp dis forward reverse cuts revCuts oldCuts span old new csp (List.Sublist.refl _) run

end DCH.Merger.Historical
