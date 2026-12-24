module

public import DCH.Incremental.Links
import Mathlib.Tactic

/-! The two monotone searches locate exactly the interval that must be
replaced. All untouched adjacency records remain valid. -/

@[expose] public section
noncomputable section
namespace DCH.Incremental
open Merger RBTree

def endRecord (left : Bool) (T : Tree) (p : Point) := (boundary left (keep left p) T).1
def endPoint (left : Bool) (T : Tree) (p : Point) := (endRecord left T p).map Neighbors.point

theorem update_cut {T S} (rep : Rep T S) {p : Point} (fresh : p ∉ S)
    (pv : p ∈ upperVertices (insert p S : Finset Point)) :
    Cut Prod.fst (upperVertices S) (upperVertices (insert p S : Finset Point)) p
      (endPoint true T p) (endPoint false T p) := by
  let B := upperVertices (insert p S : Finset Point)
  have spec (side) : (∀ q ∈ endPoint side T p, q ∈ upperVertices S ∧ q ∈ B ∧
        (if side then q.1 < p.1 else p.1 < q.1)) ∧
      ∀ q ∈ upperVertices S, q ∈ B → (if side then q.1 < p.1 else p.1 < q.1) →
        ∃ b ∈ endPoint side T p, if side then q.1 ≤ b.1 else b.1 ≤ q.1 := by
    have h := keep_best rep fresh side
    constructor
    · intro q hq
      obtain ⟨v,hv,rfl⟩ := Option.mem_map.mp hq
      obtain ⟨vt,test⟩ := h.1 v hv
      obtain ⟨cmp,vis⟩ := (keep_iff rep fresh side vt).mp test
      exact ⟨(rep.valid _ vt).vertex,vis,cmp⟩
    · intro q hq hb cmp
      obtain ⟨v,hv,rfl⟩ := rep.complete _ hq
      obtain ⟨b,bm,bound⟩ := h.2 v hv ((keep_iff rep fresh side hv).mpr ⟨cmp,hb⟩)
      exact ⟨_,Option.mem_map.mpr ⟨_,bm,rfl⟩,bound⟩
  have hl := spec true
  have hr := spec false
  simp only [Bool.false_eq_true,reduceIte] at hl hr
  refine ⟨pv,fun z hz => ⟨(hl.1 z hz).1,(hl.1 z hz).2.2⟩,fun z hz => ⟨(hr.1 z hz).1,(hr.1 z hz).2.2⟩,?_⟩
  intro q
  constructor
  · intro h
    by_cases eq : q=p
    · exact .inl eq
    have mem := (Finset.mem_insert.mp (upperVertices_subset _ h)).resolve_left eq
    have old := mem_vertexFinset.mp (JoinDelete.visible_in_child (Finset.subset_insert ..) mem
      (mem_vertexFinset.mpr h))
    have ne : q.1 ≠ p.1 := fun he => eq (upperVertex_x_injective h pv he)
    exact .inr ⟨old,ne.lt_or_gt.elim (fun lt => .inl (hl.2 _ old h lt))
      (fun gt => .inr (hr.2 _ old h gt))⟩
  · rintro (rfl | ⟨old,⟨z,hz,le⟩ | ⟨z,hz,le⟩⟩)
    · exact pv
    · obtain ⟨zv,zb,zp⟩ := hl.1 z hz
      rcases le.eq_or_lt with eq | hlt
      · exact upperVertex_x_injective old zv eq ▸ zb
      · exact surviving_left old zb hlt zp
    · obtain ⟨zv,zb,pz⟩ := hr.1 z hz
      rcases le.eq_or_lt with eq | hlt
      · exact upperVertex_x_injective zv old eq ▸ zb
      · exact surviving_right old zb hlt pz

def relink (p : Point) (l r : Option Point) (v : Neighbors) : Neighbors :=
  ⟨if v.point ∈ r then some p else v.prev, v.point,if v.point ∈ l then some p else v.next⟩

theorem relink_valid {T S p} (rep : Rep T S) (fresh : p ∉ S)
    (pv : p ∈ upperVertices (insert p S : Finset Point)) {v : Neighbors} (vt : v ∈ T)
    (survives : v.point ∈ upperVertices (insert p S : Finset Point)) :
    (relink p (endPoint true T p) (endPoint false T p) v).Valid (insert p S) := by
  have cut := update_cut rep fresh pv
  obtain ⟨old,links,links'⟩ := valid_links.mp (rep.valid _ vt)
  have ne : v.point ≠ p := fun eq => fresh (eq ▸ upperVertices_subset _ old)
  have inj : Set.InjOn negX (upperVertices S) :=
    fun _ ha _ hb e => upperVertex_x_injective ha hb (neg_inj.mp e)
  exact valid_links.mpr ⟨survives,cut.old_link upperVertex_x_injective links old survives ne,
    cut.reverse.old_link inj links' old survives ne⟩

theorem pivot_valid {T S p} (rep : Rep T S) (fresh : p ∉ S)
    (pv : p ∈ upperVertices (insert p S : Finset Point)) :
    (Neighbors.mk (endPoint true T p) p (endPoint false T p)).Valid (insert p S) := by
  have cut := update_cut rep fresh pv
  exact valid_links.mpr ⟨pv,cut.pivot_link,cut.reverse.pivot_link⟩

end DCH.Incremental
