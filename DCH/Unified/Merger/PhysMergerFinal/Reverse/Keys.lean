module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Rim
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedAccess
import Mathlib.Tactic

/-! Strict physical splitter keys on each reversed interval. The padding
vertices in the interior of the edited lane are exposed on the combined
hull, whereas all points in a held reverse band are covered. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Set
open CertRefine.PerturbBridge (guardPt wrap)
open Launch (oldInner edited family)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}

def unpadded (p : TaggedPoint) : Bool :=
  match p.tag with
  | .boundary _ => false
  | _ => true

private theorem unpadded_source (J : Inputs) (G : Finset Point) (b : Bool) :
    (source J G b).filter unpadded = (J.side b).map (real G b) := by
  have real_only : ((J.side b).map (real G b)).filter unpadded = (J.side b).map (real G b) := by
    apply List.filter_eq_self.mpr
    intro t mt
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mt
    by_cases m : p ∈ G <;> cases b <;> simp [real,m,unpadded]
  cases b <;> simpa [source,wrap,guardPt,List.filter_append,unpadded,Inputs.side] using real_only

theorem real_order {lane vs : List Loc} (legal : J.Legal)
    (as_source : lane.map Loc.point = source J G b) (sub : vs.Sublist lane)
    (no_pad : ∀ v ∈ vs, v.virtual = false) : (Candidate.keys vs).Pairwise (· < ·) := by
  have eq : (vs.map Loc.point).filter unpadded = vs.map Loc.point := by
    apply List.filter_eq_self.mpr
    intro t m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    have tag := no_pad v mv
    unfold Loc.virtual at tag
    cases e : v.point.tag <;> simp [e,unpadded] at tag ⊢
  have small := (sub.map Loc.point).filter unpadded
  rw [eq,as_source,unpadded_source] at small
  have sorted := (BaseChain.of_canonical (legal.side_canonical b)).increasing
  have keys := small.map (fun v => v.pt.1)
  rw [List.map_map,List.map_map] at keys
  apply List.Pairwise.sublist keys
  exact List.pairwise_map.mpr sorted

abbrev Block (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (tab : CandidateTable (edited w τ)) :=
  HeldSegment (oldInner w τ) (w.x.family τ (!b)) tab

def Ordered (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  ∀ {tab : CandidateTable (edited w τ)} (block : Block w τ tab),
    RoofSite (edited w τ) (oldInner w τ) (discretize (oldInner w τ) (w.x.family τ (!b)))
      (w.x.family τ (!b)) block.a.point.1 block.b.point.1 →
    ∀ vs : List Loc, vs.Sublist (w.data.lane b) →
      vs.map (Loc.eval τ) = closedPart (UpperChain (edited w τ)) block.a.point.1 block.b.point.1 →
      (Candidate.keys vs).Pairwise (· < ·)

theorem ordered (w : Work root I J K G u b flip p xs h f src out) (legal : J.Legal) :
    ∀ᶠ τ in levels, Ordered w τ := by
  filter_upwards [w.ordered,Finish.visible_padding J G b] with τ ctx padding
  obtain ⟨ctx,_⟩ := ctx
  have as_source : (w.data.lane b).map Loc.point = source J G b := (ctx.lanes b).1
  have lane : (source J G b).map (TaggedPoint.eval τ) = UpperChain (edited w τ) := by
    rw [←as_source,List.map_map]
    exact (ctx.chains b).order
  intro tab block model vs sub pts
  apply real_order legal as_source sub
  intro v mv
  by_contra virtual
  have entry := List.mem_map_of_mem (f:=Loc.eval τ) mv
  rw [pts,closedPart,List.mem_filter,decide_eq_true_eq] at entry
  have vertex : v.eval τ ∈ upperVertices (edited w τ) := mem_upperChain.mp entry.1
  have inside : v.eval τ ∈ upperClosure (oldInner w τ) := by
    apply ((mem_clippedRegion (H:=w.x.family τ (!b))).mp ?_).1
    rw [←model.clipped]
    exact closure_iff_roof.mpr ⟨model.span entry.2,
      (RoofSite.vertex_height vertex).le.trans (block.cells.polarity model _ entry.2)⟩
  have visible := padding v (by rw [←as_source];exact List.mem_map_of_mem (sub.subset mv))
    virtual (by rw [lane];exact upperChain_increasing _)
    (by rw [lane];exact block.a.span_pair block.b entry.2)
  have incl : upperClosure (oldInner w τ) ⊆ upperClosure (painted τ J G).points := by
    apply upperClosure_mono
    intro q mq
    exact Tie.side_in (List.mem_toFinset.mp mq)
  have exposed : v.eval τ ∈ upperVertices (painted τ J G).points := mem_upperChain.mp visible
  have other : v.eval τ ∈ upperVertices (oldInner w τ) :=
    ⟨inside,fun a ha b hb e => exposed.2 (incl ha) (incl hb) e⟩
  exact Finset.disjoint_left.mp ctx.fr.dis (upperVertices_subset _ other) (upperVertices_subset _ vertex)

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
