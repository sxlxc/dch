module

public import DCH.Merger.PayloadCertificate
import Mathlib.Tactic

/-! Maximality of the stored selected set. The recursion permits the same
boundary record in two adjacent cells. A pair of distinct retained point
certificates has strictly disjoint closed extents. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "C" => PointCertificate S T H

namespace SiteEnd

def Lower : End → ℝ → Prop | .selected c,x => c.right.1 < x | .equality e,x => e.point.1 ≤ x

def Upper : End → ℝ → Prop | .selected c,x => x < c.left.1 | .equality e,x => x ≤ e.point.1

theorem Lower.weaken {p : End} {x y : ℝ} (h : p.Lower x) (le : x ≤ y) : p.Lower y := by
  cases p with | selected => exact lt_of_lt_of_le h le | equality => exact le_trans h le

theorem Upper.weaken {p : End} {x y : ℝ} (h : p.Upper y) (le : x ≤ y) : p.Upper x := by
  cases p with | selected => exact lt_of_le_of_lt le h | equality => exact le_trans le h

theorem lower_of_lt (p : End) {x} (h : p.toRight.1 < x) : p.Lower x := by
  cases p with | selected => exact h | equality => exact h.le

theorem upper_of_lt (p : End) {x} (h : x < p.toLeft.1) : p.Upper x := by
  cases p with | selected => exact h | equality => exact h.le

theorem lower {p : End} {c : C} (ord : p.Ordered (.selected c)) : p.Lower c.left.1 := by
  have lim := p.exits_ordered _ ord
  cases p with | selected => exact ord.2 | equality => exact lim

theorem upper {q : End} {c : C} (ord : (SiteEnd.selected c).Ordered q) : q.Upper c.right.1 := by
  have lim := (SiteEnd.selected c).exits_ordered _ ord
  cases q with | selected => exact ord.2 | equality => exact lim

end SiteEnd

def ExtentsApart (c d : C) : Prop := c.right.1 < d.left.1 ∨ d.right.1 < c.left.1

theorem ExtentsApart.symm {c d : C} (h : ExtentsApart c d) : ExtentsApart d c := Or.symm h

structure SelectionBounds (p q : End) (Q : List C) : Prop where
  left : ∀ c ∈ Q, c ∈ p.names ∨ p.Lower c.left.1
  right : ∀ c ∈ Q, c ∈ q.names ∨ q.Upper c.right.1
  separated : ∀ c ∈ Q, ∀ d ∈ Q, c ≠ d → ExtentsApart c d

private theorem combination {p q : End} {F G : List C} (l : SelectionBounds p q F) (r : SelectionBounds p q G)
    (cross : ∀ c ∈ F, ∀ d ∈ G, c ≠ d → ExtentsApart c d) : SelectionBounds p q (F++G) := by
  refine ⟨fun c hc => (List.mem_append.mp hc).elim (l.left c) (r.left c),
    fun c hc => (List.mem_append.mp hc).elim (l.right c) (r.right c),?_⟩
  intro c hc d hd ne
  rcases List.mem_append.mp hc with a|b <;> rcases List.mem_append.mp hd with a'|b'
  · exact l.separated _ a _ a' ne
  · exact cross _ a _ b' ne
  · exact (cross _ a' _ b ne.symm).symm
  · exact r.separated _ b _ b' ne

theorem PayloadRun.selectionBounds {w : EdgeWindows S U} {p q : End} {s F work} (run : PayloadRun w p q s F work) :
    SelectionBounds p q (F.flatMap StoredBand.names) := by
  induction run with
  | zero => exact ⟨by simp,by simp,by simp⟩
  | @suspend s p q f a ord rows =>
    cases p with
    | equality =>
      cases q with
      | equality => simp [StoredBand.names,SiteEnd.names]; exact ⟨by simp,by simp,by simp⟩
      | selected c =>
        simp [StoredBand.names,SiteEnd.names]; exact ⟨by simpa [SiteEnd.names] using SiteEnd.lower ord,by simp [SiteEnd.names],by simp⟩
    | selected c =>
      cases q with
      | equality =>
        simp [StoredBand.names,SiteEnd.names]; exact ⟨by simp [SiteEnd.names],by simpa [SiteEnd.names] using SiteEnd.upper ord,by simp⟩
      | selected d =>
        simp [StoredBand.names,SiteEnd.names]
        refine ⟨?_,?_,?_⟩
        · simp [SiteEnd.names]; exact Or.inr ord.2
        · simp [SiteEnd.names]; exact Or.inr ord.2
        · intro u hu v hv ne
          simp at hu hv
          rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> first | contradiction | exact .inl ord.2 | exact .inr ord.2
  | @select s p q F m G n f a c eq l r _ _ il ir =>
    rw [List.flatMap_append]
    have len := c.origin_mem.1.trans c.origin_mem.2
    have norm {u : C} (h : u ∈ (SiteEnd.selected c).names) : u=c := List.mem_singleton.mp h
    apply combination (l:=⟨il.left,?_,il.separated⟩) (r:=⟨?_,ir.right,ir.separated⟩)
    · intro u hu v hv ne
      rcases il.right u hu with eq|lt <;> rcases ir.left v hv with eq'|gt
      · exact (ne ((norm eq).trans (norm eq').symm)).elim
      · exact .inl (norm eq ▸ gt)
      · exact .inl (norm eq' ▸ lt)
      · exact .inl ((lt_of_lt_of_le lt len).trans gt)
    · intro u hu
      apply Or.inr
      rcases il.right u hu with eq|lt
      · exact norm eq ▸ SiteEnd.upper r
      · exact (SiteEnd.upper r).weaken (le_trans (le_of_lt lt) len)
    · intro v hv
      apply Or.inr
      rcases ir.left v hv with eq|gt
      · exact norm eq ▸ SiteEnd.lower l
      · exact (SiteEnd.lower l).weaken (len.trans (le_of_lt gt))
  | @invert s p q F m G n f a e g hit _ _ il ir =>
    simp only [List.flatMap_append,List.flatMap_cons,StoredBand.names,List.nil_append]
    have gap := hit.left.2.trans hit.right.1
    have leL : p.toRight.1 ≤ e.point.1 := by
      cases p with
      | equality => exact hit.left.1
      | selected c =>
        have strict := lt_of_le_of_ne hit.left.1 (e.no_vertex c.rays.vertex)
        exact le_of_not_gt (fun bad => e.outside_selected c ⟨c.origin_mem.1.trans_lt strict,bad⟩)
    have leR : g.point.1 ≤ q.toLeft.1 := by
      cases q with
      | equality => exact hit.right.2
      | selected c =>
        have strict := lt_of_le_of_ne hit.right.2 (g.no_vertex c.rays.vertex).symm
        exact le_of_not_gt (fun bad => g.outside_selected c ⟨bad,strict.trans_le c.origin_mem.2⟩)
    have endL (u : C) hu : u.right.1 ≤ e.point.1 := (il.right u hu).resolve_left (by simp [SiteEnd.names])
    have endR (v : C) hv : g.point.1 ≤ v.left.1 := (ir.left v hv).resolve_left (by simp [SiteEnd.names])
    apply combination (l:=⟨il.left,?_,il.separated⟩) (r:=⟨?_,ir.right,ir.separated⟩)
    · exact fun u hu v hv _ => .inl (((endL u hu).trans_lt gap).trans_le (endR v hv))
    · exact fun u hu => .inr (q.upper_of_lt (((endL u hu).trans_lt gap).trans_le leR))
    · exact fun v hv => .inr (p.lower_of_lt ((leL.trans_lt gap).trans_le (endR v hv)))

theorem PayloadRun.maximal {w : EdgeWindows S U} {p q : End} {s bs work} (run : PayloadRun w p q s bs work)
    (model : RoofSite S T U H p.point.1 q.point.1) (width : p.point.1 < q.point.1)
    (all : ∀ c : C, c.origin.1 ∈ Icc p.point.1 q.point.1) :
    PointCertificate.Maximal (bs.flatMap StoredBand.names).toFinset := by
  refine ⟨?_,fun c => ?_⟩
  · intro c hc d hd ne
    have sep := run.selectionBounds.separated c (List.mem_toFinset.mp hc) d (List.mem_toFinset.mp hd) ne
    apply Set.disjoint_left.mpr
    intro x h j
    rcases sep with l|r
    · exact l.not_ge (j.1.trans h.2)
    · exact r.not_ge (h.1.trans j.2)
  · obtain ⟨d,hd,ov⟩ := run.covered model width c (all c)
    exact ⟨d,List.mem_toFinset.mpr hd,ov⟩

end DCH.Merger
