module
public import DCH.Unified.Merger.PhysMergerStep.Padding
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
  {view : SpliceView} {l r g z : Point} {tab : CandidateTable V}
  {a b p q : SiteEnd S V H} {src : CandidateTable S}
  {all : Sites src a b} {part : all.Local p q} {back : Opposite (K:=L) tab all.bands}
  {A : Inputs} {v : Point}

theorem forced (fr : FringeInput part back view l r T)
    (left : A.left.toFinset = S) (right : A.right.toFinset = V) (old : view.old = v)
    (edge : Adjacent (upperVertices A.right.toFinset) g v)
    (gate : g ∈ upperVertices A.points) (top : z ∈ upperVertices A.points)
    (mem : z ∈ A.left.toFinset) (arc : z.1 ∈ Ioo g.1 v.1) :
    0 < History.reverseCount part.live.bands ∧
    roof (UpperChain (discretize V H)) z.1 < roof (UpperChain S) z.1 ∧
    ∃ e f : EdgeEquality S V H,
      .reversed (.equality e) (.equality f) ∈ part.live.bands ∧
      z.1 ∈ Ioo e.point.1 f.point.1 := by
  subst S V v
  have adj := fr.edit.old_left_link fr.left
  have eq : l = g := upperVertex_x_injective adj.1 edge.1 (le_antisymm
    (le_of_not_gt fun h => adj.2.2.1.not_ge (edge.2.2.2 _ adj.1 h))
    (le_of_not_gt fun h => edge.2.2.1.not_ge (adj.2.2.2 _ edge.1 h)))
  subst g
  exact alternation fr gate top mem arc

private theorem transfer {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (rows : List.Forall₂ R as bs) {x : α} (hit : x ∈ as) : ∃ y ∈ bs, R x y := by
  induction rows with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp hit with rfl|m
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨y,my,ok⟩ := ih m
    exact ⟨y,List.mem_cons_of_mem _ my,ok⟩

theorem payload_required {rows : List SiteData} {bands : List (SiteBand S V H)}
    (al : List.Forall₂ (OpenBand τ T) bands rows)
    (hit : ∃ e f : EdgeEquality S V H,
      .reversed (.equality e) (.equality f) ∈ bands ∧ z.1 ∈ Ioo e.point.1 f.point.1)
    (mz : z ∈ upperVertices S) :
    ∃ y ∈ rows, z ∈ y.inner.map (Loc.eval τ) := by
  obtain ⟨e,f,m,arc⟩ := hit
  obtain ⟨y,my,ok⟩ := transfer al m
  refine ⟨y,my,?_⟩
  rw [ok.1]
  exact List.mem_filter.mpr ⟨mem_upperChain.mpr mz,decide_eq_true (Ioo_subset_Icc_self arc)⟩

theorem payload_missing {rows : List SiteData}
    (below : ∀ y ∈ rows, Below S V H τ y)
    (neg : roof (UpperChain (discretize V H)) z.1 < roof (UpperChain S) z.1) :
    ∀ y ∈ rows, z ∉ y.inner.map (Loc.eval τ) := by
  intro y my hit
  obtain ⟨i,mi,eq⟩ := List.mem_map.mp hit
  exact neg.not_ge (eq ▸ below y my i mi)

end DCH.Unified.Merger.PhysMergerStep
