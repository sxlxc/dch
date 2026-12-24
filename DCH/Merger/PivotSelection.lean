module

public import DCH.Merger.PayloadRefine
public import DCH.Merger.RepairCredit
import Mathlib.Tactic

/-! The selected pivot of a positive-width recursive call becomes an
actual stored endpoint. Keep this correspondence in the cost account. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "End" => SiteEnd S T H
local notation "C" => PointCertificate S T H
local notation "Ev" => PhaseEvent S T H

def storedOrigins (F : List (StoredBand S T H)) : Finset Point :=
  ((F.flatMap StoredBand.names).map PointCertificate.origin).toFinset

theorem PayloadRun.endpoint_names {w : EdgeWindows S U} {p q : End} {s F work} (run : PayloadRun w p q s F work)
    (width : p.point.1<q.point.1) : p.names⊆F.flatMap StoredBand.names ∧ q.names⊆F.flatMap StoredBand.names := by
  induction run with
  | zero eq => exact (width.ne eq).elim
  | suspend f a ord rows =>
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,StoredBand.names]
    exact ⟨fun _ h => List.mem_append_left _ h,fun _ h => List.mem_append_right _ h⟩
  | @select s p q F m G n f a c same l r left right ihl ihr =>
    simp only [List.flatMap_append]
    exact ⟨fun _ h => List.mem_append_left _ ((ihl l.1).1 h),fun _ h => List.mem_append_right _ ((ihr r.1).2 h)⟩
  | @invert s p q F m G n f a e g hit left right ihl ihr =>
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

structure Produced (F : List (StoredBand S T H)) (es : List Ev) : Prop where
  size : F.length≤2*es.length+1
  kept : PhaseEvent.selections es⊆storedOrigins F

theorem Produced.empty : Produced ([] : List (StoredBand S T H)) [] := ⟨by simp,by simp [PhaseEvent.selections]⟩

theorem Produced.single (b : StoredBand S T H) : Produced [b] [] := ⟨by simp,by simp [PhaseEvent.selections]⟩

theorem Produced.select {p q : End} {a : SiteInput S} (c : C) {F G : List (StoredBand S T H)} {xs ys : List Ev}
    (l : Produced F xs) (r : Produced G ys) (atCut : c∈F.flatMap StoredBand.names) :
    Produced (F++G) (xs++.selected p.point.1 q.point.1 a c::ys) := by
  have present : c.origin∈storedOrigins F := List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,atCut,rfl⟩)
  have le := l.size; have re := r.size
  refine ⟨by simp only [List.length_append,List.length_cons]; omega,?_⟩
  simp only [PhaseEvent.selections,List.filterMap_append,List.filterMap_cons,List.toFinset_append,List.toFinset_cons]
  simp only [storedOrigins,List.flatMap_append,List.map_append,List.toFinset_append]
  intro z h
  rcases Finset.mem_union.mp h with has|other
  · exact Finset.mem_union_left _ (l.kept has)
  · rcases Finset.mem_insert.mp other with rfl|h
    · exact Finset.mem_union_left _ present
    · exact Finset.mem_union_right _ (r.kept h)

theorem Produced.invert {p q : End} {a : SiteInput S} (e g : EdgeEquality S T H) {F G : List (StoredBand S T H)} {xs ys : List Ev}
    (l : Produced F xs) (r : Produced G ys) : Produced (F++.inverted e g::G) (xs++.inverted p.point.1 q.point.1 a e g::ys) := by
  have le := l.size; have re := r.size
  refine ⟨by simp only [List.length_append,List.length_cons]; omega,?_⟩
  simp only [PhaseEvent.selections,List.filterMap_append,List.filterMap_cons,List.toFinset_append]
  simp only [storedOrigins,List.flatMap_append,List.flatMap_cons,StoredBand.names,List.nil_append,List.map_append,List.toFinset_append]
  intro z h
  exact (Finset.mem_union.mp h).elim (fun v => Finset.mem_union_left _ (l.kept v)) (fun v => Finset.mem_union_right _ (r.kept v))

end DCH.Merger
