module

public import DCH.Merger.GuardedRenewal
import Mathlib.Tactic

/-! On the outside/outside branch of Phase I, the nearest old directional
handles determine forward wings and surviving working boundaries. The signs
at the true two adjacent source vertices suffice for this conclusion. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut}
local notation "Old" => SiteEnd S V G
local notation "E" => EdgeEquality S V G
local notation "C" => PointCertificate S V G
local notation "Prior" => discretize V G
namespace Historical
variable {table : CandidateTable S}

theorem before_contact (p : Old) (e : E) (le : p.point.1≤e.point.1) : p.toRight.1≤e.point.1 := by
  cases p with
  | equality => exact le
  | selected c =>
    have lt := lt_of_le_of_ne le (e.no_vertex c.rays.vertex)
    exact le_of_not_gt (fun bad => e.outside_selected c ⟨c.origin_mem.1.trans_lt lt,bad⟩)

theorem after_contact (e : E) (q : Old) (le : e.point.1≤q.point.1) : e.point.1≤q.toLeft.1 := by
  cases q with
  | equality => exact le
  | selected c =>
    have lt := lt_of_le_of_ne le (e.no_vertex c.rays.vertex).symm
    exact le_of_not_gt (fun bad => e.outside_selected c ⟨bad,lt.trans_le c.origin_mem.2⟩)

theorem site_height (p : Old) : p.point.2=roof (UpperChain S) p.point.1 := by
  cases p with
  | equality e => exact e.height
  | selected c => exact RoofSite.vertex_height c.rays.vertex

theorem Sites.negative {p q : Old} (sites : Sites table p q) {x : ℝ} (range : x∈Icc p.point.1 q.point.1)
    (negative : roof (UpperChain Prior) x < roof (UpperChain S) x) :
    ∃ e f : E, .equality e∈p::sites.records ∧ .equality f∈p::sites.records ∧
      p.point.1≤e.point.1 ∧ x∈Ioo e.point.1 f.point.1 ∧ f.point.1≤q.point.1 ∧
      ∀ t∈Ioo e.point.1 f.point.1, roof (UpperChain Prior) t < roof (UpperChain S) t := by
  have clean (u : Old) : roof (UpperChain S) u.point.1 ≤ roof (UpperChain Prior) u.point.1 :=
    (site_height u).symm.le.trans (closure_iff_roof.mp (endpoint_mem u)).2
  induction sites with
  | done p => exact (negative.not_ge ((range.1.antisymm range.2) ▸ clean p)).elim
  | @step p m q c tail ih =>
    by_cases later : m.point.1≤x
    · obtain ⟨e,f,he,hf,first,order_,last,sig⟩ := ih ⟨later,range.2⟩
      exact ⟨e,f,List.mem_cons_of_mem _ he,List.mem_cons_of_mem _ hf,c.width.le.trans first,order_,last,sig⟩
    · have strict := lt_of_not_ge later
      cases c with
      | forward a b _ sound _ => exact (negative.not_ge (sound.2 x ⟨range.1,strict.le⟩)).elim
      | reverse e f _ old =>
        have gt : e.point.1<x := lt_of_le_of_ne range.1 (fun eq => negative.not_ge (eq ▸ clean (.equality e)))
        exact ⟨e,f,.head _,.tail _ (.head _),le_rfl,⟨gt,strict⟩,tail.order,old⟩

theorem Sites.outside_wings {p q : Old} (s : Sites table p q) {v : SpliceView} {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) {Q : Finset C} {X : Finset E}
    (indexed : ∀ z∈s.records, z∈ends Q X) (a : Nearest false Q X p l.1) (b : Nearest true Q X q r.1)
    (sides : roof (UpperChain S) l.1≤roof (UpperChain Prior) l.1 ∧ roof (UpperChain S) r.1≤roof (UpperChain Prior) r.1) :
    Wings v S V G p.point.1 q.point.1 := by
  intro x range outside
  apply le_of_not_gt
  intro neg
  obtain ⟨e,f,em,fm,first,between,last,rev⟩ := s.negative (Ioo_subset_Icc_self range) neg
  have all (g : Old) (mem : g∈p::s.records) : g∈ends Q X := (List.mem_cons.mp mem).elim (fun eq => eq ▸ a.1) (indexed g)
  rcases outside with ⟨l',eq,lo⟩|⟨r',eq,hi⟩
  · have same : l=l' := Option.some.inj (left.symm.trans eq)
    subst l'
    have bound : f.point.1≤l.1 := le_of_not_gt (fun lt => (rev l.1 ⟨between.1.trans lo,lt⟩).not_ge sides.1)
    have ended : f.point.1≤p.toRight.1 := a.2.2 (.equality f) (all _ fm) bound
    exact between.2.not_ge (ended.trans ((before_contact p e first).trans between.1.le))
  · have same : r=r' := Option.some.inj (right.symm.trans eq)
    subst r'
    have bound : r.1≤e.point.1 := le_of_not_gt (fun lt => (rev r.1 ⟨lt,hi.trans between.2⟩).not_ge sides.2)
    have ended := b.2.2 (.equality e) (all _ em) (show key true (face true (.equality e)).1≤key true r.1 from neg_le_neg bound)
    change -e.point.1 ≤ -q.toLeft.1 at ended
    exact between.1.not_ge (between.2.le.trans ((after_contact f q last).trans (neg_le_neg_iff.mp ended)))

end Historical

theorem SpliceView.Valid.guard_fiber {v : SpliceView} (h : v.Valid V T) {l r z : Point} (left : v.leftEnd=some l)
    (right : v.rightEnd=some r) (out : z.1≤l.1 ∨ r.1≤z.1) :
    z∈clippedRegion (upperClosure V) G ↔ z∈clippedRegion (upperClosure T) G := by
  have same (a : Point) (u : a∈v.oldList) (w : a∈v.newList) (eq : z.1=a.1) :
      z∈clippedRegion (upperClosure V) G ↔ z∈clippedRegion (upperClosure T) G := by
    obtain ⟨mv,mt⟩ := And.intro ((h.before.vertices a).mp u) ((h.after.vertices a).mp w)
    have sV : Spans (UpperChain V) a.1 := ⟨⟨a,mem_upperChain.mpr mv,le_rfl⟩,a,mem_upperChain.mpr mv,le_rfl⟩
    have sT : Spans (UpperChain T) a.1 := ⟨⟨a,mem_upperChain.mpr mt,le_rfl⟩,a,mem_upperChain.mpr mt,le_rfl⟩
    simp only [mem_clippedRegion,closure_iff_roof,eq,sV,sT,true_and,←RoofSite.vertex_height mv,←RoofSite.vertex_height mt]
  rcases out with le|ge
  · rcases le.eq_or_lt with eq|lt
    · exact same l (by simp [SpliceView.oldList,left]) (by simp [SpliceView.newList,left]) eq
    · exact (h.outside_clipped G (.inl ⟨l,left,lt⟩)).1
  · rcases ge.eq_or_lt with eq|lt
    · exact same r (by simp [SpliceView.oldList,right]) (by simp [SpliceView.newList,right]) eq.symm
    · exact (h.outside_clipped G (.inr ⟨r,right,lt⟩)).1

theorem Historical.surviving_guards {v : SpliceView} (h : v.Valid V T) {l r : Point} (left : v.leftEnd=some l)
    (right : v.rightEnd=some r) {Q : Finset C} {X : Finset E} {p q : Old}
    (a : Nearest false Q X p l.1) (b : Nearest true Q X q r.1) :
    roof (UpperChain S) p.point.1≤cap T G p.point.1 ∧ roof (UpperChain S) q.point.1≤cap T G q.point.1 := by
  have one (z : Old) (bound : z.point.1≤l.1 ∨ r.1≤z.point.1) : roof (UpperChain S) z.point.1≤cap T G z.point.1 := by
    have old := endpoint_mem z
    rw [discretize_exact] at old
    have now := (h.guard_fiber left right bound).mp old
    exact (site_height z).symm.le.trans ((clipped_column _).mp now).2
  exact ⟨one p (.inl ((owner_before false p).trans a.2.1)),one q (.inr (neg_le_neg_iff.mp (b.2.1.trans' (owner_before true q))))⟩

end DCH.Merger
