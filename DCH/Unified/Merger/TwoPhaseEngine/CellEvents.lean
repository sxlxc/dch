module
public import DCH.Unified.Merger.TwoPhaseEngine.CellCertificate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open DCH.Merger OracleArray Overlay Set
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {W : EdgeWindows S U}
local notation "End" => SiteEnd S T H
local notation "Cert" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H

theorem CellTrace.endpoint_names {w : EdgeWindows S U} {p q : End} {s F work} (run : CellTrace w p q s F work)
    (width : p.point.1<q.point.1) : p.names⊆F.flatMap StoredBand.names ∧ q.names⊆F.flatMap StoredBand.names := by
  induction run with
  | zero eq => exact (width.ne eq).elim
  | pause f later covered ord rows =>
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,StoredBand.names]
    exact ⟨fun _ h => List.mem_append_left _ h,fun _ h => List.mem_append_right _ h⟩
  | @select s p q F m G n f i a c same l r left right ihl ihr =>
    simp only [List.flatMap_append]
    exact ⟨fun _ h => List.mem_append_left _ ((ihl l.1).1 h),fun _ h => List.mem_append_right _ ((ihr r.1).2 h)⟩
  | @invert s p q F m G n f i a e g hit left right ihl ihr =>
    simp only [List.flatMap_append,List.flatMap_cons,StoredBand.names,List.nil_append]
    constructor
    · intro c mem
      cases p with
      | equality => cases mem
      | selected c₀ =>
        have pos := lt_of_le_of_ne hit.left.1 (e.no_vertex c₀.rays.vertex)
        exact List.mem_append_left _ ((ihl pos).1 mem)
    · intro c mem
      cases q with
      | equality => cases mem
      | selected c₀ =>
        have pos := lt_of_le_of_ne hit.right.2 (Ne.symm (g.no_vertex c₀.rays.vertex))
        exact List.mem_append_right _ ((ihr pos).2 mem)

/-- Every recorded split has its actual geometric witnesses, occurs at a
different inner vertex and accounts for at most two output bands. -/
theorem CellTrace.events {p q : End} {s F es} (run : CellTrace W p q s F es)
    (model : RoofSite S T U H p.point.1 q.point.1) :
    EventList W p q es ∧ Subdivision S T H p.point.1 q.point.1 es ∧ Produced F es := by
  induction run with
  | zero => exact ⟨⟨by simp,by simp,by simp,by simp,by simp⟩,.stop ..,Produced.empty⟩
  | pause => exact ⟨⟨by simp,by simp,by simp,by simp,by simp⟩,.stop ..,Produced.single _⟩
  | @select s p q F L G R f i free c origin l r left _ il ir =>
    obtain ⟨lh,ls,lc⟩ := il (model.restrict le_rfl r.1.le)
    obtain ⟨rh,rs,rc⟩ := ir (model.restrict l.1.le le_rfl)
    let v := s.rows.get i free.real.2
    let e : Ev := .selected p.point.1 q.point.1 v c
    have loc : v.p.1 ∈ Ioo p.point.1 q.point.1 := by
      rw [show v.p = c.origin from origin.symm]
      exact ⟨l.1,r.1⟩
    have shot := shoot_pivot W v c origin l r model
    have geom := adjacentEvents e lh rh ⟨origin,shot.1,shot.2.1,Ioo_subset_Icc_self loc⟩ rfl rfl
      (congrArg Prod.fst origin).le (congrArg Prod.fst origin).symm.le loc
      ⟨p.exits_ordered _ l,(SiteEnd.selected c).exits_ordered _ r⟩
    exact ⟨geom,.selected _ _ v c origin loc ls rs,Produced.select (p:=p) (q:=q) c
      lc rc ((left.endpoint_names l.1).2 (List.mem_singleton_self c))⟩
  | @invert s p q F L G R f i free e g hit _ _ il ir =>
    let v := s.rows.get i free.real.2
    have loc : v.p.1 ∈ Ioo p.point.1 q.point.1 :=
      ⟨hit.left.1.trans_lt hit.left.2,hit.right.1.trans_le hit.right.2⟩
    obtain ⟨lh,ls,lc⟩ := il (model.restrict le_rfl (hit.left.2.trans loc.2).le)
    obtain ⟨rh,rs,rc⟩ := ir (model.restrict (loc.1.trans hit.right.1).le le_rfl)
    let event : Ev := .inverted p.point.1 q.point.1 v e g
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
    exact ⟨adjacentEvents event lh rh hit rfl rfl hit.left.2.le hit.right.1.le loc ⟨leL,leR⟩,
      .inverted _ _ v e g hit.left hit.right ls rs,Produced.invert (p:=p) (q:=q) e g lc rc⟩

end DCH.Unified.Merger.TwoPhaseEngine
