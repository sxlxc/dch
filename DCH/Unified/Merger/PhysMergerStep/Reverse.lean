module
public import DCH.Unified.Merger.DisjointCoreWindow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Set Exchange
variable {S V T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {tab : CandidateTable S} {p q : SiteEnd S V H} {ss : List SiteData}

/-- A reverse cell needs at least the first stationary vertex following
its left crossing. Convexity of the facing region forces this vertex to
precede the right crossing. -/
theorem reverse_vertex (e f : EdgeEquality S V H) (lt : e.point.1 < f.point.1)
    (above : ∀ x ∈ Ioo e.point.1 f.point.1,
      roof (UpperChain (discretize V H)) x < roof (UpperChain S) x) :
    e.r.1 ∈ Ioo e.point.1 f.point.1 := by
  refine ⟨e.column.2,lt_of_not_ge fun bad => ?_⟩
  obtain ⟨x,hx⟩ := exists_between lt
  have low := above x hx
  have edge (y) (hy : y ∈ Icc e.point.1 f.point.1) :
      roof (UpperChain S) y = edgeHeight e.l e.r y :=
    edge_roof e.edge ⟨e.column.1.le.trans hy.1,hy.2.trans bad⟩
  have a := e.height.trans (edge _ ⟨le_rfl,lt.le⟩)
  have b := f.height.trans (edge _ ⟨lt.le,le_rfl⟩)
  have pos : x ∈ Icc e.point.1 f.point.1 := Ioo_subset_Icc_self hx
  have chord := (convex_upperClosure (discretize V H)).segment_subset
    (endpoint_mem (.equality e)) (endpoint_mem (.equality f)) (chord_graph lt pos)
  have line := edgeHeight_ge_in_slab lt (m:=edgeSlope e.l e.r)
    (k:=e.l.2 - edgeSlope e.l e.r * e.l.1)
    (by rw [a];unfold edgeHeight;linarith) (by rw [b];unfold edgeHeight;linarith) pos
  apply low.not_ge
  rw [edge x pos]
  exact le_trans (by unfold edgeHeight at line ⊢;linarith : edgeHeight e.l e.r x ≤
    edgeHeight e.point f.point x) (closure_iff_roof.mp chord).2

def Below (S V : Finset Point) (H : Finset Shortcut) (τ : Params) (z : SiteData) :=
  ∀ v ∈ z.inner, roof (UpperChain S) (v.eval τ).1 ≤
    roof (UpperChain (discretize V H)) (v.eval τ).1

theorem ordinary_below (sites : Sites tab p q)
    (rows : List.Forall₂ (History.Corresponds τ) (inside sites) ss) :
    ∀ z ∈ ss, Below S V H τ z := by
  induction sites generalizing ss with
  | done => cases rows;simp
  | step cell _ ih =>
    cases cell with
    | reverse => exact ih rows
    | forward a b _ sound =>
      cases rows with
      | cons hd rest =>
        intro z hz
        rcases List.mem_cons.mp hz with rfl|later
        · intro v hv
          have mem := List.mem_map_of_mem (f:=Loc.eval τ) hv
          rw [hd.points] at mem
          exact sound.2 _ (of_decide_eq_true (List.mem_filter.mp mem).2)
        exact ih rest z later

/-- Changing tags, lines and cursors alone cannot materialize a reverse cell. -/
theorem reverse_requires_payload (sites : Sites tab p q)
    (rows : List.Forall₂ (OpenBand τ T) sites.bands ss)
    (below : ∀ z ∈ ss, Below S V H τ z) : History.reverseCount sites.bands = 0 := by
  induction sites generalizing ss with
  | done => rfl
  | step cell _ ih =>
    rw [Sites.bands] at rows
    cases rows with
    | @cons _ z _ _ hd rest =>
      cases cell with
      | forward => exact ih rest (fun _ m => below _ (.tail _ m))
      | reverse e f lt above =>
        have pos := reverse_vertex e f lt above
        have mem : e.r ∈ z.inner.map (Loc.eval τ) := by
          rw [hd.1]
          exact List.mem_filter.mpr ⟨mem_upperChain.mpr e.edge.2.1,
            decide_eq_true (Ioo_subset_Icc_self pos)⟩
        obtain ⟨v,mv,eq⟩ := List.mem_map.mp mem
        have low := below z List.mem_cons_self v mv
        rw [eq] at low
        exact (above _ pos).not_ge low |>.elim

end DCH.Unified.Merger.PhysMergerStep
