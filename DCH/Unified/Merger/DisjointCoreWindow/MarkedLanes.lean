module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedOrientation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

structure MarkedLanes (x y : Data) (r : ℕ) (b : Bool) (a : Anchors)
    (I J : Inputs) (K G : Finset Point) (gone : Finset Cut) (z : Store R_win 10)
    (g : Heap) : Prop where
  indices : Indices x b false a r gone z g
  definitions : Definitions x a b gone z
  cuts_eq : ∀ d, y.cuts d = (retainedCuts x b gone d).map (scrubCut z)
  cuts : ∀ d, Deck g r d (y.cuts d)
  archives : ∀ d, y.archive d = exterior z (x.archive d)
  oriented : OrientedHits y
  protectedPaths : ∀ d, (y.lane d).map Loc.point = source J G d ∧
    (∃ j, Tagged z.heap (y.lane d) j) ∧ ∀ q ∈ y.lane d, Live z.heap q ∧ Safe x z.heap q
  exact : ∀ᶠ τ in levels, ∀ d, Geometry τ (painted τ I K) (painted τ J G) x y d ∧
    (y.lane d).map (Loc.eval τ) = (painted τ J G).side d ∧ CurrentOwners τ y d

theorem MarkedLanes.paths {y : Data} (a₀ : MarkedLanes x y r b a I J K G gone z g) (d : Bool) :
    (y.lane d).map Loc.point = source J G d ∧
    (∃ j, Tagged z.heap (y.lane d) j) ∧ ∀ q ∈ y.lane d, Live z.heap q :=
  let m := a₀.protectedPaths d
  ⟨m.1,m.2.1,fun q h => (m.2.2 q h).1⟩

theorem marked_lanes
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f))
    (sp : Split t.heap core (retained x a ∪ (saved ∪ f))) (frame : MarkedFrame x a lo hi r t tab core)
    (part : Split z.heap g (retained x a ∪ (saved ∪ f))) (clip : Clipped r x b gone t z core g)
    (empty : gone.Nonempty → xs = [])
    (eq : ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset)
    (model : CleanSplice D r I K u cost b p xs J G false pkt h f x a lo hi y)
    (edit : PerturbedEdit I K b p xs J G false) (chords : Chords x b) :
    ∃ data, MarkedLanes x data r b a I J K G gone z g := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨chains,free,_⟩ := old_rows st
  obtain ⟨l,r',span,cur⟩ := model.plan.current
  have shape : x.lane b = (l ++ [lo]) ++ a.pivot :: hi :: r' := by simp [span]
  have sub := remaining_span (a:=a) live.graph shape
  obtain ⟨_,link⟩ := post.linked
  obtain ⟨_,vs,_,o,pts,embed,_⟩ := link.result
  rw [model.plan.side] at pts
  let marked := vs.map (assigned x lo a.pivot hi)
  let data := exteriorData x z b ((l ++ [lo]) ++ marked ++ hi :: r') gone
  have idx := marked_indices st frame sp part clip
  obtain ⟨orient,clear,off⟩ := marked_orientation st post frame clip eq model edit chords
  refine ⟨data,idx,definitions st part clip,fun _ => rfl,idx.decks,
    fun _ => rfl,exterior_oriented orient clear off marked shape,?_,?_⟩
  · have move {lane : List Loc} {j} (chain : Tagged t.heap lane j) : Tagged z.heap lane j := by
      refine clip.tagged frame.ready sp part ⟨_,frame.root,?_⟩ chain
      intro n
      change front ((x.lane false).map Loc.addr) ≠ Word.scalar n
      unfold front
      cases ((x.lane false).map Loc.addr).head? <;> simp [optPtr]
    have old := fun q m => marked_safe (q:=q) st post sp part clip m
    intro d
    by_cases side : d = b
    · subst d
      have main := chains b
      rw [shape] at main free
      obtain ⟨j,chain⟩ := o.changed main free sub
      simp only [data,exteriorData,ite_true]
      refine ⟨cur _ pts,⟨j,move (chain.embed embed)⟩,?_⟩
      intro q m
      rcases List.mem_append.mp m with left|right
      · rcases List.mem_append.mp left with left|mid
        · exact old q (sub (List.mem_append_left _ left))
        have none : gone = ∅ := by
          by_contra nonempty
          rw [empty (Finset.nonempty_iff_ne_empty.mpr nonempty)] at pts
          have nil : marked = [] := by simpa [packet,marked] using pts
          simp [nil] at mid
        rw [clip.unchanged none]
        exact ⟨Live.embed embed (o.live (.inr mid)),patch_safe o (fun _ m => site_stays st m) embed mid⟩
      exact old q (sub (List.mem_append_right _ right))
    have diff (q) (m : q ∈ x.lane d) (u) (n : u ∈ x.lane b) : q.node ≠ u.node := by
      intro same
      have equal := (nodeInj live.graph (inAll m) (inAll n)).mp same
      exact side ((lane_side live.graph m).symm.trans (equal ▸ lane_side live.graph n : q.side = b))
    have other : x.lane d ⊆ remaining x a.pivot := by
      intro q m
      exact mem_remaining.mpr ⟨inAll m,fun e => diff q m a.pivot (by simp [span]) (congrArg _ e)⟩
    have chain := o.unchanged (chains d) other (fun q m =>
      ⟨diff q m lo (by simp [span]),diff q m hi (by simp [span])⟩)
    have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
    simp only [data,exteriorData,ite_eq_right side]
    exact ⟨by rw [ne];exact model.plan.other,⟨_,move (chain.embed embed)⟩,fun q m => old q (other m)⟩
  have now := assigned_source (vs:=vs) model edit shape (assigned_points.symm.trans pts) gone z
  filter_upwards [eq,prep.logic.cert,edit.geometry,now] with τ exact_ cert step owned
  exact fun d => ⟨geometry step.1 (cert.directions d) exact_ _ _,owned d⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
