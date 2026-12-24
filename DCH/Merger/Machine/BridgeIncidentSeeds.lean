module

public import DCH.Merger.Machine.BridgeEditedSurvivor
public import DCH.Merger.Machine.BridgeOrdinaryBudget

/-! Bypasses for the two old mixed edges incident to the removed public
pivot. Their original crossing, ray, or gap source pair is archived by
the old merger. The new destination on the edited side is its facing
splice neighbor. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

/-- A surviving-side endpoint and the original pair of source vertices
belonging to one old mixed bridge. -/
inductive IncidentSeed (V S : Finset Point) (pivot : Point)
  | left (r a b : Point) (fixed : r∈S)
      (edge : Adjacent (upperVertices (V∪S : Finset Point)) pivot r)
      (event : BridgeEvent V S pivot r a b)
  | right (l a b : Point) (fixed : l∈S)
      (edge : Adjacent (upperVertices (S∪V : Finset Point)) l pivot)
      (event : BridgeEvent S V l pivot a b)

namespace IncidentSeed
variable {V S T : Finset Point} {pivot : Point}

def edge : IncidentSeed V S pivot → Point×Point
  | .left r .. => (pivot,r)
  | .right l .. => (l,pivot)

def fixedPair : IncidentSeed V S pivot → Point×Point
  | .left r _ b .. => (b,r)
  | .right l a _ .. => (a,l)

def editedPair (v : SpliceView) : IncidentSeed V S pivot → Option (Point×Point)
  | .left _ a _ .. => if a=v.old then none else v.rightEnd.map (a,·)
  | .right _ _ b .. => if b=v.old then none else v.leftEnd.map (b,·)

/-- Face coordinates are included even if a degenerate, absent, or
deleted source generates no usable jump. -/
def boundary (v : SpliceView) : IncidentSeed V S pivot → List Point
  | .left r a b .. => [a,b,r]++v.rightEnd.toList
  | .right l a b .. => [a,b,l]++v.leftEnd.toList

theorem boundary_count (v : SpliceView) (u : IncidentSeed V S pivot) : (u.boundary v).length≤4 := by
  cases u with
  | left => cases h : v.rightEnd <;> simp [boundary,h]
  | right => cases h : v.leftEnd <;> simp [boundary,h]

theorem fixed_valid (pv : pivot∈V) (u : IncidentSeed V S pivot) :
    Nonempty (SurvivingArc S V u.fixedPair.1 u.fixedPair.2) := by
  cases u with
  | left r a b owned adj ev => exact SurvivingArc.right ev adj pv owned
  | right l a b owned adj ev => exact SurvivingArc.left ev adj owned pv

theorem edited_valid {v : SpliceView} (h : v.Valid V T) (shrinks : upperClosure T⊆upperClosure V)
    (dis : Disjoint T S) (pv : v.old∈V) (u : IncidentSeed V S v.old) {s t : Point}
    (member : u.editedPair v=some (s,t)) : EditedArc T S s t := by
  cases u with
  | left r a b owned adj ev =>
    obtain ⟨live,w,neighbor,eq⟩ : a≠v.old ∧ ∃ w, v.rightEnd=some w ∧ (a,w)=(s,t) := by
      by_cases dead : a=v.old
      · simp [editedPair,dead] at member
      · exact ⟨dead,Option.map_eq_some_iff.mp (by simpa only [editedPair,dead,ite_false] using member)⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact EditedArc.deleted_left h shrinks dis ev adj pv owned neighbor live
  | right l a b owned adj ev =>
    obtain ⟨live,w,neighbor,eq⟩ : b≠v.old ∧ ∃ w, v.leftEnd=some w ∧ (b,w)=(s,t) := by
      by_cases dead : b=v.old
      · simp [editedPair,dead] at member
      · exact ⟨dead,Option.map_eq_some_iff.mp (by simpa only [editedPair,dead,ite_false] using member)⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact EditedArc.deleted_right h shrinks dis ev adj owned pv neighbor live

def strict (k : Point×Point) (q : Point) := q.1∈Ioo (min k.1.1 k.2.1) (max k.1.1 k.2.1)

theorem cover_fixed (pv : pivot∈V) (u : IncidentSeed V S pivot) (v : SpliceView) {q : Point}
    (own : q∈upperVertices S) (outside : q∉upperClosure V)
    (span : q.1∈Ioo u.edge.1.1 u.edge.2.1) : q∈u.boundary v ∨ strict u.fixedPair q := by
  cases u with
  | left r a b owned adj ev =>
    change q.1∈Ioo pivot.1 r.1 at span
    have le := ((ev.covers adj pv owned ⟨span.1.le,span.2.le⟩).2 own outside).1
    rcases le.eq_or_lt with eq|lt
    · have match_ := upperVertex_x_injective (ev.sources adj pv owned).2.1 own eq
      simp [←match_,boundary]
    · exact .inr (by simpa [strict,fixedPair,min_eq_left (lt.trans span.2).le,max_eq_right (lt.trans span.2).le] using And.intro lt span.2)
  | right l a b owned adj ev =>
    change q.1∈Ioo l.1 pivot.1 at span
    have le := ((ev.covers adj owned pv ⟨span.1.le,span.2.le⟩).1 own outside).2
    rcases le.eq_or_lt with eq|lt
    · have match_ := upperVertex_x_injective own (ev.sources adj owned pv).1 eq
      simp [match_,boundary]
    · exact .inr (by simpa [strict,fixedPair,min_eq_right (span.1.trans lt).le,max_eq_left (span.1.trans lt).le] using And.intro span.1 lt)

theorem cover_edited {v : SpliceView} (h : v.Valid V T) (pv : v.old∈V) (u : IncidentSeed V S v.old) {q : Point}
    (own : q∈upperVertices V) (outside : q∉upperClosure S)
    (span : q.1∈Ioo u.edge.1.1 u.edge.2.1) : q∈u.boundary v ∨ ∃ k,u.editedPair v=some k ∧ strict k q := by
  cases u with
  | left r a b owned adj ev =>
    change q.1∈Ioo v.old.1 r.1 at span
    obtain ⟨t,_,next,loc⟩ := deleted_left_covered h ev adj pv owned own outside span
    rcases loc with src|target|⟨_,inner⟩
    · simp [src,boundary]
    · simp [target,boundary,next]
    · have live : a≠v.old := fun eq => (span.1.trans inner.2).ne (congrArg Prod.fst eq.symm)
      exact .inr ⟨(a,t),by simp [editedPair,live,next],by simpa [strict,min_eq_right (inner.1.trans inner.2).le,max_eq_left (inner.1.trans inner.2).le] using inner⟩
  | right l a b owned adj ev =>
    change q.1∈Ioo l.1 v.old.1 at span
    obtain ⟨t,_,prev,loc⟩ := deleted_right_covered h ev adj owned pv own outside span
    rcases loc with src|target|⟨_,inner⟩
    · simp [src,boundary]
    · simp [target,boundary,prev]
    · have live : b≠v.old := fun eq => (inner.1.trans span.2).ne (congrArg Prod.fst eq)
      exact .inr ⟨(b,t),by simp [editedPair,live,prev],by simpa [strict,min_eq_left (inner.1.trans inner.2).le,max_eq_right (inner.1.trans inner.2).le] using inner⟩

end IncidentSeed
end DCH.Merger.Physical.BridgeCode
