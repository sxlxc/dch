module

public import DCH.Merger.BoundaryExtension
import Mathlib.Tactic

/-! Aggressive spacing on the old outer hull bounds the unchanged portion
of a Phase-II extension. A stored boundary cell contains no mark except
its own selected endpoint's outgoing ray. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {V S : Finset Point} {K : Finset Shortcut} {table : CandidateTable V}
local notation "C" => PointCertificate V S K
local notation "E" => EdgeEquality V S K
local notation "End" => SiteEnd V S K

theorem Archived.no_selection {a b : End} (old : Archived table a b) {Q : Finset C} (has : ∀ u∈a.names++b.names, u∈Q)
    (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (c : C) (mem : c∈Q) (within : c.origin.1∈Icc a.point.1 b.point.1) :
    c∈a.names++b.names := by
  have bits := old.valid.1.search_covered old.valid.2.2.1 old.valid.2.2.2 ⟨c.origin,c.rays⟩ within
  obtain ⟨u,m,x,cu,uu⟩ := SiteEnd.covers c within bits
  by_cases same : c=u
  · exact same ▸ m
  · exact (Set.disjoint_left.mp (apart mem (has u m) same) cu uu).elim

private theorem below {Q : Finset C} (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (c : C) (inQ : c∈Q)
    (a : End) (owns : ∀ u∈a.names, u∈Q) (lt : c.origin.1<a.point.1) : c.right.1≤a.point.1 := by
  cases a with
  | equality e => exact before_contact (.selected c) e lt.le
  | selected u =>
    apply le_of_not_gt
    intro pastEnd
    have diff : c≠u := fun eq => lt.ne (congrArg (fun p : C => p.origin.1) eq)
    exact Set.disjoint_left.mp (apart inQ (owns u (by simp [SiteEnd.names])) diff) ⟨c.origin_mem.1.trans lt.le,pastEnd.le⟩ u.origin_mem

private theorem above {Q : Finset C} (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) (c : C) (inQ : c∈Q)
    (b : End) (owns : ∀ u∈b.names, u∈Q) (lt : b.point.1<c.origin.1) : b.point.1≤c.left.1 := by
  cases b with
  | equality e => exact after_contact e (.selected c) lt.le
  | selected u =>
    apply le_of_not_gt
    intro pastEnd
    have diff : c≠u := fun eq => lt.ne (congrArg (fun p : C => p.origin.1) eq.symm)
    exact Set.disjoint_left.mp (apart inQ (owns u (by simp [SiteEnd.names])) diff) ⟨pastEnd.le,lt.le.trans c.origin_mem.2⟩ u.origin_mem

theorem Archived.marker_owner {a b : End} (old : Archived table a b) {Q : Finset C} {X : Finset E}
    (has : ∀ u∈a.names++b.names, u∈Q) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (noEq : ∀ e∈X, e.point.1∉Ioo a.point.1 b.point.1) (z : Point) (mem : z∈fields Q X) (range : z.1∈Ioo a.point.1 b.point.1) :
    ∃ c∈a.names++b.names, z=c.left ∨ z=c.right := by
  rcases mem_fields false mem with ⟨c,m,left|right⟩|⟨e,hit,rfl⟩
  rotate_right
  · exact (noEq e hit range).elim
  all_goals
    have incident : z=c.left ∨ z=c.right := by first | exact .inl right | exact .inr left
    have within : z.1∈c.interval := by rcases incident with rfl|rfl <;> exact ⟨by first | rfl | exact c.origin_mem.1.trans c.origin_mem.2,by first | rfl | exact c.origin_mem.1.trans c.origin_mem.2⟩
    have low : a.point.1≤c.origin.1 := le_of_not_gt (fun past => range.1.not_ge (within.2.trans
      (below apart c m a (fun u h => has u (List.mem_append_left _ h)) past)))
    have hi : c.origin.1≤b.point.1 := le_of_not_gt (fun past => range.2.not_ge
      ((above apart c m b (fun u h => has u (List.mem_append_right _ h)) past).trans within.1))
    exact ⟨c,old.no_selection has apart c m ⟨low,hi⟩,incident⟩

theorem old_extension_columns {Q : Finset C} {X : Finset E} (p : C) (e : E) (old : Archived table (.selected p) (.equality e))
    (pick : p∈Q) (hit : e∈X) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (noEq : ∀ z∈X, z.point.1∉Ioo p.origin.1 e.point.1) {zone : Set ℝ} (outer : Ioo p.origin.1 e.point.1⊆zone)
    (spaced : SpliceView.SpacedOn S K (fields Q X) zone) :
    openColumns (UpperChain (discretize S K)) p.origin.1 e.point.1≤9 := by
  have sub : (fields Q X).filter (fun z => z.1∈Ioo p.origin.1 e.point.1)⊆{p.right} := by
    intro z mem
    obtain ⟨m,r⟩ := Finset.mem_filter.mp mem
    obtain ⟨c,names,ends⟩ := old.marker_owner (by simpa [SiteEnd.names]) apart noEq z m r
    have same : c=p := by simpa [SiteEnd.names] using names
    subst c
    rcases ends with rfl|rfl
    · exact (r.1.not_ge p.origin_mem.1).elim
    · simp
  have le := Finset.card_le_card sub
  have ⟨lo,m,h⟩ := (brackets (sel_end (X:=X) pick)).1
  have close := SpliceView.density_columns_on spaced p.origin.1 e.point.1 outer ⟨lo,m,h⟩
    ⟨e.point,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hit),le_rfl⟩
  simp only [SpliceView.markerCount] at close
  simp only [Finset.card_singleton] at le
  omega

theorem old_extension_columns_after {Q : Finset C} {X : Finset E} (p : C) (e : E) (old : Archived table (.equality e) (.selected p))
    (pick : p∈Q) (hit : e∈X) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (noEq : ∀ z∈X, z.point.1∉Ioo e.point.1 p.origin.1) {zone : Set ℝ} (outer : Ioo e.point.1 p.origin.1⊆zone)
    (spaced : SpliceView.SpacedOn S K (fields Q X) zone) :
    openColumns (UpperChain (discretize S K)) e.point.1 p.origin.1≤9 := by
  have sub : (fields Q X).filter (fun z => z.1∈Ioo e.point.1 p.origin.1)⊆{p.left} := by
    intro z mem
    obtain ⟨m,r⟩ := Finset.mem_filter.mp mem
    obtain ⟨c,names,ends⟩ := old.marker_owner (by simpa [SiteEnd.names]) apart noEq z m r
    have same : c=p := by simpa [SiteEnd.names] using names
    subst c
    rcases ends with rfl|rfl
    · simp
    · exact (r.2.not_ge p.origin_mem.2).elim
  have le := Finset.card_le_card sub
  have ⟨hi,m,h⟩ := (brackets (sel_end (X:=X) pick)).2
  have close := SpliceView.density_columns_on spaced e.point.1 p.origin.1 outer
    ⟨e.point,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hit),le_rfl⟩ ⟨hi,m,h⟩
  simp only [SpliceView.markerCount] at close
  simp only [Finset.card_singleton] at le
  omega

end DCH.Merger
