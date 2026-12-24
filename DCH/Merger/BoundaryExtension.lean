module

public import DCH.Merger.ExtendedCell
import Mathlib.Tactic

/-! The two one-sided residual pieces after a mixed Phase I are joined to
their old boundary sites. Extending either side uses a real old open
splitter and the concrete portion of the replacement packet up to the
new contact. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray TreeSplitter
open scoped Classical
variable {V T S : Finset Point} {K G : Finset Shortcut} {table : CandidateTable V}
local notation "Old" => PointCertificate V S K
local notation "New" => PointCertificate T S K
local notation "OldEq" => EdgeEquality V S K
local notation "Event" => EdgeEquality S T G
local notation "D" => discretize S K
local notation "U" => discretize T G
local notation "Arr" => ColumnArray (UpperChain T)

theorem SpliceView.Valid.in_patch (v : SpliceView) (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) {x : ℝ} (range : x∈Ioo l.1 r.1) : InnerSpan (UpperChain T) x :=
  ⟨⟨l,mem_upperChain.mpr ((edit.after.vertices l).mp (by simp [SpliceView.newList,left])),range.1⟩,
    ⟨r,mem_upperChain.mpr ((edit.after.vertices r).mp (by simp [SpliceView.newList,right])),range.2⟩⟩

private theorem roof_shrunk {x : ℝ} (span : Spans (UpperChain T) x) (shrink : upperClosure T⊆upperClosure V) :
    roof (UpperChain T) x≤roof (UpperChain V) x :=
  (closure_iff_roof.mp (shrink ((closure_iff_roof (p:=(x,roof (UpperChain T) x))).mpr ⟨span,le_rfl⟩))).2

theorem extend_before_to {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (p : Old) (e : OldEq) (f : Event) (old : Archived table (.selected p) (.equality e))
    (oldHit : e.point.1∈Ioo l.1 v.old.1) (newHit : f.point.1∈Ioo l.1 r.1) (order : e.point.1≤f.point.1)
    (former : RoofSite V S D K p.origin.1 e.point.1) (reverse : RoofSite T S D K p.origin.1 f.point.1)
    (forward : RoofSite S T U G e.point.1 f.point.1)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (shrink : upperClosure T⊆upperClosure V)
    (frag : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain U) x<roof (UpperChain S) x)
    (tab : CandidateTable T) (arr : Arr) (v₁ : arr.Valid p.origin.1) (v₂ : arr.Valid f.point.1) :
    ∃ (a : New) (b : EdgeEquality T S K), a.origin=p.origin ∧ b.point=f.point ∧
      Nonempty (Extended tab arr (.selected a) (.equality b) old.cell.energy v.fresh.length) := by
  have pe : p.origin.1<e.point.1 := old.valid.2.1.1
  have pl := edit.left_target_covers left p.rays.vertex (pe.trans oldHit.2)
  have parts := edit.extend_left left right pl oldHit newHit
  have pref : p.origin∈closedPart (UpperChain V) p.origin.1 e.point.1 :=
    List.mem_filter.mpr ⟨mem_upperChain.mpr p.rays.vertex,decide_eq_true ⟨le_rfl,pe.le⟩⟩
  have pv := mem_upperChain.mp (List.mem_filter.mp (parts ▸ List.mem_append_left _ pref)).1
  obtain ⟨a,ap⟩ := PointCertificate.exists_at pv p.inside
  obtain ⟨b,bf⟩ := f.exchange cuts revCuts reverse ⟨pe.le.trans order,le_rfl⟩ (SpliceView.Valid.in_patch v edit left right newHit)
  have size := congrArg List.length old.valid.1.points
  simp only [List.length_map,Slice.length_items,SiteEnd.point] at size
  have count := (List.filter_sublist (p:=fun z : Point => decide (z.1≤f.point.1)) (l:=v.fresh)).length_le
  have short : (closedPart (UpperChain T) p.origin.1 f.point.1).length∈Icc old.saved.rows.size (old.saved.rows.size+v.fresh.length) := by
    rw [parts,List.length_append,←size]
    exact ⟨Nat.le_add_right ..,Nat.add_le_add_left count _⟩
  have positive (x : ℝ) (inside : x∈Ioo p.origin.1 f.point.1) : roof (UpperChain T) x≤roof (UpperChain D) x := by
    have range := Ioo_subset_Icc_self inside
    rcases le_or_gt x e.point.1 with prior|post
    · exact (roof_shrunk (reverse.innerSpan x range) shrink).trans (old.bandSound former x ⟨inside.1.le,prior⟩)
    have mid := (show x∈Ioo e.point.1 f.point.1 from ⟨post,inside.2⟩)
    exact (reverse_polarity forward (reverse.restrict pe.le le_rfl) cuts revCuts
      ((discretize_innerSpan (T:=S) (H:=K) x).mp (reverse.outerSpan x range)) (Ioo_subset_Icc_self mid) (frag x mid)).le
  have prior : old.cell.energy=sliceCredit old.saved.rows := rfl
  refine ⟨a,b,ap,bf,?_⟩
  rw [prior]
  apply extension_refine old.saved.rows _ tab arr
  · simpa only [SiteEnd.point,ap] using v₁
  · simpa only [SiteEnd.point,bf] using v₂
  · exact ⟨by simpa only [SiteEnd.point,ap,bf] using pe.trans_le order,trivial⟩
  · simpa only [SiteEnd.point,ap,bf] using reverse
  · simpa only [SiteEnd.point,ap,bf] using short
  · simpa only [SiteEnd.point,ap,bf] using positive

theorem extend_before {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (p : Old) (e : OldEq) (f : Event) (old : Archived table (.selected p) (.equality e))
    (oldHit : e.point.1∈Ioo l.1 v.old.1) (newHit : f.point.1∈Ioo l.1 r.1) (order : e.point.1<f.point.1)
    (former : RoofSite V S D K p.origin.1 e.point.1) (reverse : RoofSite T S D K p.origin.1 f.point.1)
    (forward : RoofSite S T U G e.point.1 f.point.1)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (shrink : upperClosure T⊆upperClosure V)
    (frag : (SiteBand.reversed (S:=S) (T:=T) (H:=G) (.cut e.point.1) (.equality f)).Sound U)
    (tab : CandidateTable T) (arr : Arr) (v₁ : arr.Valid p.origin.1) (v₂ : arr.Valid f.point.1) :
    ∃ (a : New) (b : EdgeEquality T S K), a.origin=p.origin ∧ b.point=f.point ∧
      Nonempty (Extended tab arr (.selected a) (.equality b) old.cell.energy v.fresh.length) :=
  extend_before_to edit left right p e f old oldHit newHit order.le former reverse forward cuts revCuts shrink frag.2.2 tab arr v₁ v₂

theorem extend_after_to {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (q : Old) (f : OldEq) (e : Event) (old : Archived table (.equality f) (.selected q))
    (oldHit : f.point.1∈Ioo v.old.1 r.1) (newHit : e.point.1∈Ioo l.1 r.1) (order : e.point.1≤f.point.1)
    (former : RoofSite V S D K f.point.1 q.origin.1) (reverse : RoofSite T S D K e.point.1 q.origin.1)
    (forward : RoofSite S T U G e.point.1 f.point.1)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (shrink : upperClosure T⊆upperClosure V)
    (frag : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain U) x<roof (UpperChain S) x)
    (tab : CandidateTable T) (arr : Arr) (v₁ : arr.Valid e.point.1) (v₂ : arr.Valid q.origin.1) :
    ∃ (a : EdgeEquality T S K) (b : New), a.point=e.point ∧ b.origin=q.origin ∧
      Nonempty (Extended tab arr (.equality a) (.selected b) old.cell.energy v.fresh.length) := by
  have fq : f.point.1<q.origin.1 := old.valid.2.1.1
  have rq := edit.right_target_covers right q.rays.vertex (oldHit.1.trans fq)
  have parts := edit.extend_right left right rq oldHit newHit
  have suf : q.origin∈closedPart (UpperChain V) f.point.1 q.origin.1 :=
    List.mem_filter.mpr ⟨mem_upperChain.mpr q.rays.vertex,decide_eq_true ⟨fq.le,le_rfl⟩⟩
  have qv := mem_upperChain.mp (List.mem_filter.mp (parts ▸ List.mem_append_right _ suf)).1
  obtain ⟨b,bq⟩ := PointCertificate.exists_at qv q.inside
  obtain ⟨a,ae⟩ := e.exchange cuts revCuts reverse ⟨le_rfl,order.trans fq.le⟩ (SpliceView.Valid.in_patch v edit left right newHit)
  have size := congrArg List.length old.valid.1.points
  simp only [List.length_map,Slice.length_items,SiteEnd.point] at size
  have count := (List.filter_sublist (p:=fun z : Point => decide (e.point.1≤z.1)) (l:=v.fresh)).length_le
  have short : (closedPart (UpperChain T) e.point.1 q.origin.1).length∈Icc old.saved.rows.size (old.saved.rows.size+v.fresh.length) := by
    rw [parts,List.length_append,←size]
    change _ ≤ _ ∧ _ ≤ _
    constructor <;> omega
  have positive (x : ℝ) (inside : x∈Ioo e.point.1 q.origin.1) : roof (UpperChain T) x≤roof (UpperChain D) x := by
    have range := Ioo_subset_Icc_self inside
    rcases le_or_gt f.point.1 x with prior|pre
    · exact (roof_shrunk (reverse.innerSpan x range) shrink).trans (old.bandSound former x ⟨prior,inside.2.le⟩)
    have mid := (show x∈Ioo e.point.1 f.point.1 from ⟨inside.1,pre⟩)
    exact (reverse_polarity forward (reverse.restrict le_rfl fq.le) cuts revCuts
      ((discretize_innerSpan (T:=S) (H:=K) x).mp (reverse.outerSpan x range)) (Ioo_subset_Icc_self mid) (frag x mid)).le
  have prior : old.cell.energy=sliceCredit old.saved.rows := rfl
  refine ⟨a,b,ae,bq,?_⟩
  rw [prior]
  apply extension_refine old.saved.rows _ tab arr
  · simpa only [SiteEnd.point,ae] using v₁
  · simpa only [SiteEnd.point,bq] using v₂
  · exact ⟨by simpa only [SiteEnd.point,ae,bq] using order.trans_lt fq,trivial⟩
  · simpa only [SiteEnd.point,ae,bq] using reverse
  · simpa only [SiteEnd.point,ae,bq] using short
  · simpa only [SiteEnd.point,ae,bq] using positive

theorem extend_after {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (q : Old) (f : OldEq) (e : Event) (old : Archived table (.equality f) (.selected q))
    (oldHit : f.point.1∈Ioo v.old.1 r.1) (newHit : e.point.1∈Ioo l.1 r.1) (order : e.point.1<f.point.1)
    (former : RoofSite V S D K f.point.1 q.origin.1) (reverse : RoofSite T S D K e.point.1 q.origin.1)
    (forward : RoofSite S T U G e.point.1 f.point.1)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (shrink : upperClosure T⊆upperClosure V)
    (frag : (SiteBand.reversed (S:=S) (T:=T) (H:=G) (.equality e) (.cut f.point.1)).Sound U)
    (tab : CandidateTable T) (arr : Arr) (v₁ : arr.Valid e.point.1) (v₂ : arr.Valid q.origin.1) :
    ∃ (a : EdgeEquality T S K) (b : New), a.point=e.point ∧ b.origin=q.origin ∧
      Nonempty (Extended tab arr (.equality a) (.selected b) old.cell.energy v.fresh.length) :=
  extend_after_to edit left right q f e old oldHit newHit order.le former reverse forward cuts revCuts shrink frag.2.2 tab arr v₁ v₂

end DCH.Merger
