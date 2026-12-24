module
public import DCH.Unified.Merger.DisjointCoreFront.EditedEdges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Padded)
open scoped Classical

variable {x : Data} {I J : Inputs} {b d : Bool} {a : Anchors} {lo hi : Loc} {t : Params}
  {z : SiteData} {o : OwnerRec} {r : ℕ} {h : Heap} {H : Finset Point} {u : Point → ℕ}

def CrossingAt (t : Params) (J : Inputs) (d : Bool) (o : OwnerRec) (p : Point) : Prop :=
  let S := (J.side d).toFinset
  let T := (J.side (!d)).toFinset
  ∃ (e : EdgeEquality S T ∅) (f : EdgeEquality T S ∅), e.point = p ∧ f.point = p ∧
    o.leftSrc.eval t = e.l ∧ o.rightSrc.eval t = f.r

theorem owner_crossing (c : Certificate t J x) (m : z ∈ x.archive d) (own : o ∈ z.owner) :
    ∃ p, CrossingAt t J d o p ∧ (o.left.eval t).1 < p.1 ∧ p.1 < (o.right.eval t).1 := by
  obtain ⟨_,_,left,right,e,f,same,low,high,span⟩ := (c.directions d).crossings z m o own
  refine ⟨e.point,⟨e,f,rfl,same.symm,?_,?_⟩,span⟩
  · rw [← left];exact low.2.1
  rw [← right];exact high.2.1

theorem lost_owner (g : Graph x r h) (pad : Padded I J) (c : Certificate t J x)
    (n : Neighbors x b a lo hi) (mem : o ∈ owners x) {p : Point} (at_ : CrossingAt t J d o p)
    (span : p.1 ∈ Set.Ioo (lo.eval t).1 (hi.eval t).1) :
    o ∈ crossingOwners x lo a.pivot hi := by
  obtain ⟨z,m,own⟩ := List.mem_filterMap.mp mem
  obtain ⟨_,_,both⟩ := owner_access g m own
  obtain ⟨pre,post,lane⟩ := n.span
  have inj {dir : Bool} {v : Loc} (mv : v ∈ x.lane b)
      (eq : (o.src dir).eval t = v.eval t) : o.src dir = v :=
    List.inj_on_of_nodup_map (eval_simple pad c) (both dir) (inAll mv) eq
  have pick {dir : Bool} {v : Loc} (mv : v ∈ x.lane b)
      (eq : (o.src dir).eval t = v.eval t) : o ∈ bySource x v dir :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,inj mv eq⟩
  obtain ⟨left,right⟩ := edited_edges pad.legal c n
  obtain ⟨e,f,ep,fp,src,dst⟩ := at_
  rw [crossingOwners,Finset.mem_union,Finset.mem_union,Finset.mem_union]
  by_cases same : b = d
  · subst d
    left
    rw [← ep] at span
    rcases (edge_in_edit left right e).mp span with l|r
    · exact .inl (pick (by simp [lane]) (src.trans (Prod.mk.inj l).1))
    exact .inr (pick (by simp [lane]) (src.trans (Prod.mk.inj r).1))
  have eq : b = !d := by cases b <;> cases d <;> first | rfl | exact (same rfl).elim
  subst b
  right
  rw [← fp] at span
  rcases (edge_in_edit left right f).mp span with l|r
  · exact .inl (pick (by simp [lane]) (dst.trans (Prod.mk.inj l).2))
  exact .inr (pick (by simp [lane]) (dst.trans (Prod.mk.inj r).2))

/-- The same four symbolic source slots cover the old equalities throughout
the perturbation filter. The two contact slots cover the incident edges. -/
theorem damage_cover (g : Graph x r h) (l : Logical x I H u) (n : Neighbors x b a lo hi) :
    ∀ᶠ t in levels, ∀ d, ∀ z ∈ x.archive d, ∀ o ∈ z.owner,
      ∃ p, CrossingAt t (painted t I H) d o p ∧
        (o.left = a.pivot ∨ o.right = a.pivot ∨
         p.1 ∈ Set.Ioo (lo.eval t).1 (hi.eval t).1 → o ∈ damageOwners x lo a.pivot hi) := by
  filter_upwards [l.geometry] with t spec
  obtain ⟨pad,c,_⟩ := spec
  intro d z m o own
  obtain ⟨p,hit,_⟩ := owner_crossing c m own
  have mem : o ∈ owners x := List.mem_filterMap.mpr ⟨z,both_mem m,own⟩
  refine ⟨p,hit,?_⟩
  rintro (eq|eq|span)
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,eq⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mem,eq⟩))
  exact Finset.mem_union_right _ (lost_owner g pad c n mem hit span)

end DCH.Unified.Merger.DisjointCoreFront
