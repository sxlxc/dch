module

public import DCH.Unified.Merger.MergerInit.Slider
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Ray

variable {T : Finset Point} {d : Bool} {a b p z l r : Point}

theorem Line.meet (h : Line T d a b p z)
    (edge : (⟨l,r⟩ : Edge) ∈ edges (UpperChain T)) (lr : l.1 < r.1)
    (ml : l ∈ UpperChain T) (mr : r ∈ UpperChain T)
    (lo : earlier d l.1 z.1) (hi : ¬ earlier d r.1 z.1) :
    (homMeet a b l r).2.2 ≠ 0 ∧ (homMeet a b l r).1 / (homMeet a b l r).2.2 = z.1 := by
  have bounds : l.1 ≤ z.1 ∧ z.1 ≤ r.1 := by cases d <;> simp [earlier] at * <;> grind
  obtain ⟨⟨u,mu,lu⟩,v,mv,rv⟩ := (interior_iff_roof.mp h.inside).1
  have dir := h.direction
  have inside : InnerSpan (UpperChain T) z.1 := by
    cases d
    · exact ⟨⟨l,ml,lo⟩,v,mv,lt_trans dir rv⟩
    exact ⟨⟨u,mu,lt_trans lu dir⟩,r,mr,lt_of_not_ge hi⟩
  have roof := Rim.at_roof h.boundary inside
  have hit : z.2 = edgeHeight l r z.1 := by
    have top := (graph_roof (upperChain_increasing T) (z.1,edgeHeight l r z.1)).mp
      ⟨_,edge,bounds,rfl⟩
    exact roof.trans top.2.symm
  have slope : edgeSlope a b ≠ edgeSlope l r := by
    intro eq
    have line (x : ℝ) : edgeHeight a b x = edgeHeight l r x := by
      have same := h.height.symm.trans hit
      unfold edgeHeight at same ⊢
      rw [eq] at same ⊢
      linarith
    cases d
    · have atLeft : l.2 = edgeHeight a b l.1 := by rw [line];simp [edgeHeight]
      have miss := (h.threshold ml).mpr lo
      simp [oriented _ _ _ h.increasing,← atLeft] at miss
    have atRight : r.2 = edgeHeight a b r.1 := by
      rw [line];exact (Edge.on_right (e:=⟨l,r⟩) (.inl lr)).2
    apply hi
    apply (h.threshold mr).mp
    simp [oriented _ _ _ h.increasing,← atRight]
  obtain ⟨den,x⟩ := meetFormula ⟨a,b⟩ ⟨l,r⟩ h.increasing lr slope
  refine ⟨den,x.trans ?_⟩
  dsimp only [abscissa,Edge.intercept]
  rw [div_eq_iff (sub_ne_zero.mpr slope)]
  have same := h.height.symm.trans hit
  unfold edgeHeight at same
  linarith

variable {t : Params} {c : Slider} {x : ℝ}

theorem Located.first {q : TaggedPoint} {qs : List TaggedPoint}
    (loc : Located t T ⟨[],q::qs⟩ d x) (span : Spans (UpperChain T) x) :
    (q.eval t).1 = x := by
  obtain ⟨v,m,le⟩ := span.1
  have low := loc.future q List.mem_cons_self
  have sorted := upperChain_increasing T
  rw [← loc.chain] at m sorted
  change v ∈ q.eval t :: _ at m
  have l : (q.eval t).1 ≤ v.1 := by
    rcases List.mem_cons.mp m with rfl|m
    · exact le_rfl
    exact ((List.pairwise_cons.mp sorted).1 _ m).le
  cases d <;> simp [earlier] at low <;> linarith

theorem Located.last {q : TaggedPoint} {qs : List TaggedPoint}
    (loc : Located t T ⟨q::qs,[]⟩ d x) (span : Spans (UpperChain T) x) :
    (q.eval t).1 = x := by
  obtain ⟨v,m,le⟩ := span.2
  have high := loc.past q List.mem_cons_self
  have sorted := upperChain_increasing T
  rw [← loc.chain] at m sorted
  simp only [Slider.all,List.reverse_cons,List.append_nil,List.map_append,List.map_singleton] at m sorted
  have l : v.1 ≤ (q.eval t).1 := by
    rcases List.mem_append.mp m with m|m
    · exact ((List.pairwise_append.mp sorted).2.2 _ m _ List.mem_cons_self).le
    rw [List.mem_singleton] at m;exact le_of_eq (congrArg Prod.fst m)
  cases d <;> simp [earlier] at high <;> linarith

def answer (a b : TaggedPoint) (c : Slider) : SymX :=
  match c.back,c.front with
  | q::_,v::_ => .meet a b q v
  | [],v::_ => .point v
  | q::_,[] => .point q
  | [],[] => .point a

theorem answer_spec {u v : TaggedPoint} (h : Line T d (u.eval t) (v.eval t) p z)
    (loc : Located t T c d z.1) :
    (answer u v c).denominatorsNeZero t ∧ (answer u v c).evalX t = z.1 := by
  have span := (closure_iff_roof.mp (show z ∈ upperClosure T from
    (isClosed_upperClosure T).closure_eq ▸ h.boundary.1)).1
  rcases c with ⟨_|⟨q,qs⟩,_|⟨r,rs⟩⟩
  · obtain ⟨w,m,_⟩ := span.1
    rw [← loc.chain] at m;contradiction
  · exact ⟨trivial,loc.first span⟩
  · exact ⟨trivial,loc.last span⟩
  obtain ⟨edge,lt⟩ := loc.edge
  exact h.meet edge lt (loc.vertex (by simp [Slider.all])) (loc.vertex (by simp [Slider.all]))
    (loc.past _ List.mem_cons_self) (loc.future _ List.mem_cons_self)

end Ray
end DCH.Unified.Merger.MergerInit
