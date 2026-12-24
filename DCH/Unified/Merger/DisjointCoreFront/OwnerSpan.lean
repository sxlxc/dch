module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.DisjointCoreFront.OwnerLinks
public import DCH.Merger.Multiplicity
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore PerturbCmp
open TieBookWrapper (Heap)
open scoped Classical

variable {x : Data} {I J : Inputs} {H : Finset Point} {u : Point → ℕ} {r : ℕ}
  {h : Heap} {t : Params} {d : Bool} {o q : OwnerRec}

theorem owner_span (g : Graph x r h) (c : BareCertificate t J x) (legal : J.Legal)
    (m : o ∈ owners x) :
    Adjacent (upperVertices J.points) (o.left.eval t) (o.right.eval t) ∧
    (o.left.eval t).1 ≤ (o.leftSrc.eval t).1 ∧
    (o.leftSrc.eval t).1 < (o.rightSrc.eval t).1 ∧
    (o.rightSrc.eval t).1 ≤ (o.right.eval t).1 := by
  have adj := ((initialBridges_correct J legal _ _).mp
    (c.bridges.mem_iff.mp (List.mem_map_of_mem m))).1
  obtain ⟨s,n,own⟩ := List.mem_filterMap.mp m
  obtain ⟨b,mz⟩ : ∃ b, s ∈ x.archive b := by
    rcases List.mem_append.mp n with a|a
    · exact ⟨false,a⟩
    exact ⟨true,a⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mz
  obtain ⟨_,l,a,_⟩ := ((g.resident b).rows i hi).2.2.2.2 o own
  have side (v : Loc) (mem : v ∈ x.all) : v.eval t ∈ (J.side v.side).toFinset := by
    obtain ⟨_,_,hit,_⟩ := locate_node g mem
    rw [List.mem_toFinset,← (c.directions _).source]
    exact List.mem_map_of_mem (List.mem_of_getElem? hit)
  obtain ⟨opp,can⟩ := c.sources _ n o own
  have both : (J.side o.left.side).toFinset ∪ (J.side o.right.side).toFinset = J.points := by
    rw [opp]
    cases o.left.side <;> simp [Inputs.side,Inputs.points,Finset.union_comm]
  obtain ⟨_,_,la,ab,br,_⟩ := can.sources (by rw [both];exact adj) (side _ l) (side _ a)
  exact ⟨adj,la,ab,br⟩

/-- The left source lies in the left-closed, right-open span. The right
source lies in the opposite half-open span. Both maps are injective. -/
theorem owner_source_unique_before (g : Graph x r h) (l : BareLogical x I H u)
    (a : o ∈ owners x) (b : q ∈ owners x) (eq : o.src d = q.src d) : o = q := by
  obtain ⟨t,pad,c,_⟩ := l.geometry.exists
  obtain ⟨p,pa,ab,br⟩ := owner_span g c pad.legal a
  obtain ⟨s,sc,cd,de⟩ := owner_span g c pad.legal b
  have same : o.edge t = q.edge t := by
    by_contra ne
    rcases edges_ordered upperVertex_x_injective p s ne with before|after_
    · cases d
      · change o.leftSrc = q.leftSrc at eq
        rw [← eq] at sc
        exact ab.not_ge (br.trans (before.trans sc))
      change o.rightSrc = q.rightSrc at eq
      rw [← eq] at cd
      exact cd.not_ge (br.trans (before.trans sc))
    cases d
    · change o.leftSrc = q.leftSrc at eq
      rw [eq] at pa
      exact cd.not_ge (de.trans (after_.trans pa))
    change o.rightSrc = q.rightSrc at eq
    rw [eq] at ab
    exact ab.not_ge (de.trans (after_.trans pa))
  have nd := (c.bridges.map Prod.fst).nodup_iff.mpr (bridge_contacts pad.legal false)
  rw [List.map_map] at nd
  exact List.inj_on_of_nodup_map nd a b (congrArg Prod.fst same)

theorem owner_source_unique (g : Graph x r h) (l : Logical x I H u)
    (a : o ∈ owners x) (b : q ∈ owners x) (eq : o.src d = q.src d) : o = q :=
  owner_source_unique_before g l.bare a b eq

end DCH.Unified.Merger.DisjointCoreFront
