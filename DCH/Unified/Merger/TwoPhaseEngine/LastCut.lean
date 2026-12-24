module
public import DCH.Unified.Merger.TwoPhaseEngine.EastGate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}

open Set Exchange ColumnRay
variable {S V T : Finset Point} {H L : Finset Shortcut} {view : SpliceView}
  {l y : Point} {tab : CandidateTable V} {src : CandidateTable S}
  {a c i j : SiteEnd S V H} {all : Sites src a c} {part : all.Local i j}
  {back : Opposite (K:=L) tab all.bands}

theorem last_cut (sites : Sites src i j) (lt : i.point.1 < j.point.1) :
    j.point.1 ∈ sites.cuts := by
  induction sites with
  | done => exact (lt_irrefl _ lt).elim
  | step cell tail ih =>
    rw [Sites.cuts,List.mem_cons]
    rcases tail.order.eq_or_lt with eq|h
    · exact .inl eq.symm
    exact .inr (ih h)

theorem east_bound (fr : FringeInput part back view l y T)
    (top : y ∈ upperVertices (S ∪ V : Finset Point)) : y.1 ≤ j.point.1 := by
  have edge := (fr.edit.old_right_link fr.right).2.1
  have away := Finset.disjoint_left.mp fr.oldDis.symm (upperVertices_subset _ edge)
  have out : y ∉ upperClosure S := by
    intro m
    apply (upperVertex_iff_erase (upperVertices_subset _ top)).mp top
    exact upperClosure_mono (show S ⊆ (S ∪ V).erase y from fun _ h =>
      Finset.mem_erase.mpr ⟨fun eq => away (eq ▸ h),Finset.mem_union_left _ h⟩) m
  have span := span_between (endpoint_inner a) (endpoint_inner c) fr.high
  let z : Point := (y.1,roof (UpperChain S) y.1)
  have sz : z ∈ upperClosure S := closure_iff_roof.mpr ⟨span,le_rfl⟩
  have vz : z ∈ upperClosure V := closure_iff_roof.mpr
    ⟨(closure_iff_roof.mp (show y ∈ upperClosure V from edge.1)).1,
      (le_of_not_ge (fun h => out (closure_iff_roof.mpr ⟨span,h⟩))).trans
        (RoofSite.vertex_height edge).le⟩
  have clipped := (clipped_classification fr.cuts sz).1.mpr vz
  rw [←discretize_exact] at clipped
  have sign : y.1 ∈ forwardZone S V H := (closure_iff_roof.mp clipped).2
  have last {j : SiteEnd S V H} (ch : Choice true all.certs
      all.equalities y.1 view.old.1 j) : y.1 ≤ j.point.1 := by
    cases ch with
    | inside _ _ _ _ neg => exact (neg sign).elim
    | outside near => exact neg_le_neg_iff.mp ((GuardIndex.owner_before true _).trans near.2.1)
  exact last fr.last

theorem final_uncovered {scan : deleted D r u p f s} (a : Slab τ (ofScan scan))
    (visible : VisibleSuccessor (painted τ (single p) ∅) (TieBookWrapper.winner τ (single p) ∅ p)) :
    a.w.faces.q.point.1 ∈ a.w.faces.part.live.cuts ∧
      ∀ vs ⊆ scan.patch.rows, ¬ Exact.Spans vs τ a.w.faces.q.point := by
  obtain ⟨g,edge,gate⟩ := visible
  have adj := a.fr.edit.old_right_link a.fr.right
  rw [a.old] at adj
  have eq : scan.hi.eval τ = g := upperVertex_x_injective adj.2.1 edge.2.1
    (le_antisymm (adj.2.2.2 _ edge.2.1 edge.2.2.1) (edge.2.2.2 _ adj.2.1 adj.2.2.1))
  subst g
  have upper := east_bound a.fr gate
  refine ⟨last_cut _ (a.w.faces.left.trans a.w.faces.right),?_⟩
  rintro vs sub ⟨_,z,m,gt⟩
  have hit := List.mem_map_of_mem (f:=Loc.eval τ) (sub m)
  rw [a.patch,SpliceView.patch,a.fr.left,a.fr.right,a.fresh] at hit
  have ends : z.eval τ = scan.lo.eval τ ∨ z.eval τ = scan.hi.eval τ := by
    simpa [packet] using hit
  rcases ends with west|east
  · rw [west] at gt
    exact gt.not_ge (((a.fr.edit.old_left_link a.fr.left).2.2.1.trans
      (a.fr.edit.old_right_link a.fr.right).2.2.1).le.trans upper)
  rw [east] at gt
  exact gt.not_ge upper

theorem singleton_uncovered (p : Point) :
    ∃ D r u f s, ∃ scan : deleted D r u p f s, ∀ᶠ τ in levels,
      ∃ e : UnifiedInput τ scan, e.w.faces.q.point.1 ∈ e.w.faces.part.live.cuts ∧
        ∀ vs ⊆ scan.patch.rows, ¬ Exact.Spans vs τ e.w.faces.q.point := by
  obtain ⟨D,r,u,f,s,scan,_⟩ := reachable_padding p
  refine ⟨D,r,u,f,s,scan,?_⟩
  filter_upwards [unifiedInput_exists scan,visible_successor (single_delete p) rfl]
    with τ h top using ⟨h.some,final_uncovered h.some.toSlab top⟩

end DCH.Unified.Merger.TwoPhaseEngine
