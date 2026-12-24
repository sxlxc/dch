module

public import DCH.Merger.ReverseMarkerCount
import Mathlib.Tactic

/-! Confinement of reverse streaks to the true source patch when the
surviving working guards extend through old forward polarity. Classify
the old reverse records from their stored signs and the new records
from the unchanged clipped fibers outside the splice. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "Prior" => discretize V G
local notation "U" => discretize T G
local notation "C" => PointCertificate V S K

def Wings (v : SpliceView) (S V : Finset Point) (G : Finset Shortcut) (l r : ℝ) : Prop :=
  ∀ x∈Ioo l r, v.Outside x → roof (UpperChain S) x≤roof (UpperChain (discretize V G)) x

def Sites.reverseAt {p q : Old} : Sites table p q → ℝ → Prop
  | .done _,_ => False
  | .step (.forward ..) tail,x => tail.reverseAt x
  | .step (.reverse e f ..) tail,x => x∈Ioo e.point.1 f.point.1 ∨ tail.reverseAt x

theorem Sites.old_reverse {p q : Old} (s : Sites table p q) {x : ℝ} (marked : s.reverseAt x) :
    x∈Ioo p.point.1 q.point.1 ∧ roof (UpperChain Prior) x<roof (UpperChain S) x := by
  induction s with
  | done => cases marked
  | @step p q r cell tail ih =>
    have w := cell.width
    cases cell with
    | forward a b saved sound width =>
      obtain ⟨range,low⟩ := ih marked
      exact ⟨⟨w.trans range.1,range.2⟩,low⟩
    | reverse e f width prior =>
      rcases marked with head|rest
      · exact ⟨⟨head.1,head.2.trans_le tail.order⟩,prior _ head⟩
      · obtain ⟨range,low⟩ := ih rest
        exact ⟨⟨width.trans range.1,range.2⟩,low⟩

theorem Sites.marker_card {p q : Old} (s : Sites table p q) (E : Finset Point) :
    s.reverseMarkers E=(E.filter fun z => s.reverseAt z.1).card := by
  induction s with
  | done p =>
    have eq : E.filter (fun z => (Sites.done (table:=table) p).reverseAt z.1)=∅ := Finset.ext (fun _ => ⟨fun h => ((Finset.mem_filter.mp h).2 : False).elim,fun h => by cases h⟩)
    rw [eq]; rfl
  | @step p q r cell tail ih =>
    cases cell with
    | forward => exact ih
    | reverse e f width prior =>
      let A := E.filter fun z => z.1∈Ioo e.point.1 f.point.1
      let B := E.filter fun z => tail.reverseAt z.1
      have dis : Disjoint A B := Finset.disjoint_left.mpr (fun z ha hb =>
        (Finset.mem_filter.mp ha).2.2.asymm (tail.old_reverse (Finset.mem_filter.mp hb).2).1.1)
      have eq : E.filter (fun z => (Sites.step (.reverse e f width prior) tail).reverseAt z.1)=A∪B := by
        ext z; simp [A,B,Sites.reverseAt]; tauto
      rw [eq,Finset.card_union_of_disjoint dis]
      change A.card+tail.reverseMarkers E=A.card+B.card
      rw [ih]

theorem Sites.ten_markers {p q : Old} (s : Sites table p q) {v : SpliceView} (edit : v.Valid V T)
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (wings : Wings v S V G p.point.1 q.point.1) (Q : Finset C)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (E : Finset Point)
    (belongs : ∀ z∈E, z∈MarkerGap.selectedMarkers Q ∨ ∃ e : EdgeEquality S V G, e.point=z) :
    s.reverseMarkers E≤10 := by
  have sub : E.filter (fun z => s.reverseAt z.1) ⊆ (MarkerGap.selectedMarkers Q).filter (fun z => z.1∈Icc l.1 r.1) := by
    intro z hz
    obtain ⟨mem,inRev⟩ := Finset.mem_filter.mp hz
    obtain ⟨range,lower⟩ := s.old_reverse inRev
    have valid : z.1∈Icc l.1 r.1 := ⟨le_of_not_gt (fun h => lower.not_ge (wings _ range (.inl ⟨l,left,h⟩))),
      le_of_not_gt (fun h => lower.not_ge (wings _ range (.inr ⟨r,right,h⟩)))⟩
    refine Finset.mem_filter.mpr ⟨?_,valid⟩
    rcases belongs z mem with good|⟨e,rfl⟩
    · exact good
    · have oldRoof := endpoint_mem (.equality e)
      have high := (closure_iff_roof.mp oldRoof).2
      exact (lower.not_ge (e.height.symm.le.trans high)).elim
  rw [s.marker_card E]
  exact (Finset.card_le_card sub).trans (edit.ten_exits left right Q apart)

def reverseAt (b : SiteBand S T G) (x : ℝ) : Prop :=
  match b with
  | .reversed a b => x∈Ioo a.column b.column
  | .ordinary _ => False

theorem reverse_range {b : SiteBand S T G} {x : ℝ} (h : reverseAt b x) : x∈Ioo b.lo b.hi := by
  cases b with | ordinary => cases h | reversed => exact h

theorem active_columns (L : List Point) (b : SiteBand S T G) :
    b.reverseColumns L=L.countP (fun z => decide (reverseAt b z.1)) := by
  cases b with
  | ordinary b =>
    symm
    apply List.countP_eq_zero.mpr; intro z _ h
    exact (show reverseAt (.ordinary b) z.1 from of_decide_eq_true h)
  | reversed a b =>
    unfold SiteBand.reverseColumns openColumns
    apply List.countP_congr
    intro v _
    let P := reverseAt (.reversed a b : SiteBand S T G) v.1
    have right : @decide P (Classical.propDecidable P)=true ↔ P := @decide_eq_true_iff P (Classical.propDecidable P)
    exact (@decide_eq_true_iff (v.1∈Ioo a.column b.column) _).trans right.symm

theorem Tiling_columns {l r : ℝ} {F : List (SiteBand S T G)} (tiles : SiteBand.Tiling U l r F) (L : List Point) :
    (F.map (SiteBand.reverseColumns L)).sum=L.countP (fun z => decide (∃ b∈F, reverseAt b z.1)) := by
  induction tiles with
  | nil => simp
  | @cons b r F sound width rest ih =>
    simp only [List.map_cons,List.sum_cons,ih,active_columns]
    have no (x : ℝ) (hit : reverseAt b x) : ¬∃ c∈F, reverseAt c x := by
      rintro ⟨c,hc,y⟩
      exact (reverse_range hit).2.not_ge ((rest.restrictions c hc).2.1.trans (reverse_range y).1.le)
    clear ih
    induction L with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.countP_cons,decide_eq_true_eq]
      have choices : (∃ c∈b::F, reverseAt c z.1) ↔ reverseAt b z.1 ∨ ∃ c∈F, reverseAt c z.1 := by simp
      split_ifs <;> first | omega | grind

theorem confined {l r : ℝ} {F : List (SiteBand S T G)} (tiles : SiteBand.Tiling U l r F)
    {v : SpliceView} (edit : v.Valid V T) (wings : Wings v S V G l r)
    (oldSpan : ∀ x∈Icc l r, Spans (UpperChain Prior) x) :
    ∀ b∈F, ∀ x, reverseAt b x → ¬v.Outside x := by
  intro b hb x hit off
  obtain ⟨sound,lo,_,hi⟩ := tiles.restrictions b hb
  obtain ⟨a,c⟩ := reverse_range hit
  have rng : x∈Ioo l r := ⟨lo.trans_lt a,c.trans_le hi⟩
  have oldRoof : (x,roof (UpperChain Prior) x)∈upperClosure Prior := closure_iff_roof.mpr ⟨oldSpan x (Ioo_subset_Icc_self rng),le_rfl⟩
  rw [discretize_exact] at oldRoof
  have changed := ((edit.outside_clipped G (p:=(x,roof (UpperChain Prior) x)) off).1).mp oldRoof
  rw [←discretize_exact] at changed
  have roofLe := (closure_iff_roof.mp changed).2
  cases b with
  | ordinary => cases hit
  | reversed u t => exact (sound.2.2 x hit).not_ge ((wings x rng off).trans roofLe)

end DCH.Merger.Historical
