module
public import DCH.Unified.Merger.PhysMergerStep.Exterior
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
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {tab : CandidateTable V} {bands : List (SiteBand S V H)}

private theorem outside {z : Point} (top : z ∈ upperVertices (S ∪ V : Finset Point))
    (away : z ∉ S) : z ∉ upperClosure S := by
  intro m
  apply (upperVertex_iff_erase (upperVertices_subset _ top)).mp top
  refine upperClosure_mono (show S ⊆ (S ∪ V).erase z from ?_) m
  exact fun _ h => Finset.mem_erase.mpr ⟨fun eq => away (eq ▸ h),Finset.mem_union_left _ h⟩

private theorem count_pos {e f : ReverseEnd S V H}
    (hit : .reversed e f ∈ bands) : 0 < History.reverseCount bands := by
  induction bands with
  | nil => contradiction
  | cons a bs ih =>
    cases a with
    | reversed => simp [History.reverseCount]
    | ordinary => exact ih (by simpa using hit)

theorem alternation {a b p q : SiteEnd S V H} {src : CandidateTable S}
    {all : Sites src a b} {part : all.Local p q} {back : Opposite (K:=L) tab all.bands}
    (fr : FringeInput part back view l r T)
    (west : l ∈ upperVertices (S ∪ V : Finset Point))
    {z : Point} (top : z ∈ upperVertices (S ∪ V : Finset Point)) (mem : z ∈ S)
    (arc : z.1 ∈ Ioo l.1 view.old.1) :
    0 < History.reverseCount part.live.bands ∧
    roof (UpperChain (discretize V H)) z.1 < roof (UpperChain S) z.1 ∧
    ∃ e f : EdgeEquality S V H,
      .reversed (.equality e) (.equality f) ∈ part.live.bands ∧
      z.1 ∈ Ioo e.point.1 f.point.1 := by
  have right := neg_lt_neg_iff.mp
    (fr.last.bound (neg_lt_neg (fr.edit.old_right_link fr.right).2.2.1))
  have edge := (fr.edit.old_left_link fr.left).1
  have out := outside west (Finset.disjoint_left.mp fr.oldDis.symm
    (upperVertices_subset _ edge))
  have span := span_between (endpoint_inner a) (endpoint_inner b) fr.low
  let y : Point := (l.1,roof (UpperChain S) l.1)
  have sy : y ∈ upperClosure S := closure_iff_roof.mpr ⟨span,le_rfl⟩
  have vy : y ∈ upperClosure V := closure_iff_roof.mpr
    ⟨(closure_iff_roof.mp (show l ∈ upperClosure V from edge.1)).1,
      (le_of_not_ge (fun h => out (closure_iff_roof.mpr ⟨span,h⟩))).trans
        (RoofSite.vertex_height edge).le⟩
  have clipped := (clipped_classification fr.cuts sy).1.mpr vy
  rw [←discretize_exact] at clipped
  have sign : l.1 ∈ forwardZone S V H := (closure_iff_roof.mp clipped).2
  have first {p : SiteEnd S V H} (ch : Choice false all.certs
      all.equalities l.1 view.old.1 p) : p.point.1 ≤ l.1 := by
    cases ch with
    | inside _ _ _ _ neg => exact (neg sign).elim
    | outside near => exact (GuardIndex.owner_before false _).trans near.2.1
  have pos : z.1 ∈ Icc p.point.1 q.point.1 :=
    ⟨(first fr.first).trans arc.1.le,arc.2.le.trans right.le⟩
  have absent := outside (S:=V) (V:=S) (z:=z) (by rw [Finset.union_comm];exact top)
    (Finset.disjoint_left.mp fr.oldDis mem)
  have neg : roof (UpperChain (discretize V H)) z.1 < roof (UpperChain S) z.1 := by
    by_contra! h
    have hit : z ∈ upperClosure (discretize V H) := closure_iff_roof.mpr
      ⟨span_between (endpoint_mem p) (endpoint_mem q) pos,
        (closure_iff_roof.mp (show z ∈ upperClosure S from ?_)).2.trans h⟩
    · rw [discretize_exact] at hit
      exact absent hit.1
    exact subset_upperClosure _ mem
  obtain ⟨e,f,hit,_,_,pos',_⟩ := part.live.negative_band pos neg
  exact ⟨count_pos hit,neg,e,f,hit,pos'⟩

end DCH.Unified.Merger.PhysMergerStep
