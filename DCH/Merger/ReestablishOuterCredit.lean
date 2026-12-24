module

public import DCH.Merger.ReestablishJoinedCredit
public import DCH.Merger.SpliceSecondPaid
import Mathlib.Tactic

/-! Charge the outer columns visited by a joined reverse streak. The old
boundary gaps stay in the old negative region and contain no intervening
crossing. Only the columns in the working slab can consume exposure credit. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "C" => PointCertificate V S K
local notation "Rev" => EdgeEquality V S K
local notation "Old" => SiteEnd S V G
local notation "U" => discretize T G
local notation "D" => discretize S K
local notation "Prior" => discretize V G

theorem outer_gap {a b : SiteEnd V S K} (cell : Archived tab a b) (model : RoofSite V S D K a.point.1 b.point.1)
    (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (revCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S)) :
    Ioo a.point.1 b.point.1⊆reverseZone S V G ∧ ∀ c : Rev, c.point.1∉Ioo a.point.1 b.point.1 := by
  have good : (Band.normal a b).Sound D := ⟨SiteEnd.covered_gap a b cell.valid.2.1
    (cell.valid.1.search_covered cell.valid.2.2.1 cell.valid.2.2.2),cell.bandSound model⟩
  have was (c : SiteEnd V S K) : c.point∈upperClosure Prior := by
    rw [discretize_exact]
    exact (clipped_classification formerCuts (endpoint_outer c)).1.mpr (endpoint_inner c)
  constructor
  · intro x inside
    let u : Point := (x,roof (UpperChain Prior) x)
    have vx : u∈upperClosure Prior := closure_iff_roof.mpr ⟨span_between (was a) (was b) (Ioo_subset_Icc_self inside),le_rfl⟩
    rw [discretize_exact] at vx
    exact (interior_iff_roof.mp (forward_below good gp dis (mem_clippedRegion.mp vx).1 inside)).2
  · intro c inside
    exact c.facing.2 ((clipped_classification revCuts c.inner).2.mpr (forward_below good gp dis c.inner inside))

theorem joined_columns {p q : C} {e f : Rev} (L : Archived tab (.selected p) (.equality e)) (R : Archived tab (.equality f) (.selected q))
    (lm : RoofSite V S D K p.origin.1 e.point.1) (rm : RoofSite V S D K f.point.1 q.origin.1)
    (gp : GeneralPosition (V∪S : Finset Point)) (dis : Disjoint V S)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (revCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    {Q : Finset C} {X : Finset Rev} (pi : p∈Q) (qi : q∈Q) (em : e∈X) (fm : f∈X)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (spaced : SpliceView.SpacedOn S K (fields Q X) (reverseZone S V G)) {x y : ℝ} (lo : p.origin.1≤x) (hi : y≤q.origin.1)
    (sep : e.point.1<f.point.1) :
    closedColumns (UpperChain D) x y ≤ openColumns (UpperChain D) e.point.1 f.point.1+24 := by
  obtain ⟨leZone,lno⟩ := outer_gap L lm gp dis formerCuts revCuts
  obtain ⟨riZone,rno⟩ := outer_gap R rm gp dis formerCuts revCuts
  have lw := old_extension_columns p e L pi em apart (fun z _ => lno z) leZone spaced
  have rw_ := old_extension_columns_after q f R qi fm apart (fun z _ => rno z) riZone spaced
  have bound (A : List Point) : closedColumns A x y ≤ closedColumns A p.origin.1 e.point.1+closedColumns A e.point.1 f.point.1+closedColumns A f.point.1 q.origin.1 := by
    induction A with
    | nil => rfl
    | cons z A ih =>
      simp only [closedColumns,List.countP_cons,decide_eq_true_eq,mem_Icc] at ih ⊢
      split_ifs <;> grind
  have cut (a b : ℝ) := closed_open_columns (UpperChain D) (upperChain_increasing D) a b
  have a := cut p.origin.1 e.point.1
  have b := cut e.point.1 f.point.1
  have c := cut f.point.1 q.origin.1
  have whole := bound (UpperChain D)
  omega

/-- When the fused slab has two cuts, its entire open span is a reverse
streak. The old marker count and the drops on exposed stationary vertices
pay its new outer scan. -/
theorem Sites.cut_columns {p q : Old} (sites : Sites table p q) {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (wings : Wings v S V G p.point.1 q.point.1)
    (Q : Finset C) (E : Finset Point) (spaced : SpliceView.SpacedOn S K E (reverseZone S V G))
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (marks : Historical.ReverseMarks S V G E)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (formerCuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T) (shrunk : upperClosure T⊆upperClosure V)
    (domains : ∀ x∈Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {F : List (SiteBand S T G)} (clean : SiteBand.Fused U p.point.1 q.point.1 F) {x y : ℝ} (placed : SiteBand.reversed (.cut x) (.cut y)∈F)
    (old new : Finset Point) (csp : ℕ) :
    openColumns (UpperChain D) x y ≤ 50+5*sites.cuts.length+intervalWeight S (phaseDrop S V T old new csp) p.point.1 q.point.1 := by
  have newCuts (h : Shortcut) (mem : h∈G) := (formerCuts h mem).shrink (Subset.rfl : upperClosure S⊆_) shrunk
  have revCuts (h : Shortcut) (mem : h∈K) := (oldCuts h mem).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have forward := RoofSite.on_domains gp dis newCuts domains
  have reverse := RoofSite.on_domains (Finset.union_comm S T ▸ gp) dis.symm revCuts (fun u h => (domains u h).symm)
  have start : x=p.point.1 := (clean.ends _ placed).1 rfl
  have stop : y=q.point.1 := (clean.ends _ placed).2 rfl
  subst x y
  have sign := (clean.tiling.restrictions _ placed).1.2.2
  have billed := reserve_columns oldCuts p.point.1 q.point.1 (fun u hu =>
    reverse_polarity forward reverse newCuts revCuts (domains u (Ioo_subset_Icc_self hu)).1 (Ioo_subset_Icc_self hu) (sign u hu)) old new csp
  have before := sites.old_columns spaced marks oldGP oldDis
  have ten := sites.ten_markers edit left right wings Q apart E belongs
  omega

end DCH.Merger.Historical
