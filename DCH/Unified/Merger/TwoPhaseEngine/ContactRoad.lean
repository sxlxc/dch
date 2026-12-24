module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactMerge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Set
variable {S : Finset Point} {xs : List Loc} {a b : Point} {loc : Point → Loc}

def Arc (e : Bool) (S : Finset Point) (a b : Point) :=
  Adjacent (upperVertices S) (Wing.left e a b) (Wing.right e a b)

theorem Arc.points (edge : Arc east S a b) :
    a ∈ upperVertices S ∧ b ∈ upperVertices S ∧ axis east a.1 < axis east b.1 := by
  cases east
  · exact ⟨edge.2.1,edge.1,neg_lt_neg edge.2.2.1⟩
  exact ⟨edge.1,edge.2.1,edge.2.2.1⟩

structure Road (pick : Bool) (f : Heap) (e : Bool) (τ : Params) (xs : List Loc)
    (S : Finset Point) (loc : Point → Loc) : Prop where
  eval : ∀ a ∈ upperVertices S, (loc a).eval τ = a
  mem : ∀ a ∈ upperVertices S, loc a ∈ xs
  step : ∀ a b, Arc e S a b → Link pick f e (loc a) (loc b)

def roofAt (e : Bool) (S : Finset Point) (x : ℝ) := roof (UpperChain S) (axis e x)

theorem Road.segment (path : Road pick f east τ xs S loc) (edge : Arc east S a b) :
    Segment east τ xs (roofAt east S) (loc a) (loc b) := by
  obtain ⟨ma,mb,lt⟩ := edge.points
  refine ⟨path.mem _ ma,path.mem _ mb,by rwa [col,col,path.eval _ ma,path.eval _ mb],?_⟩
  intro z m
  simp only [col,path.eval _ ma,path.eval _ mb] at m
  rw [height,path.eval _ ma,path.eval _ mb,roofAt]
  cases east
  · change Adjacent _ b a at edge
    have span : -z ∈ Icc b.1 a.1 := by
      simp only [axis,Bool.false_eq_true,ite_false,mem_Icc] at m
      exact ⟨by linarith [m.2],by linarith [m.1]⟩
    change edgeHeight a b (-z) = roof (UpperChain S) (-z)
    rw [edge_roof edge span,edgeHeight,edgeHeight,edgeSlope,edgeSlope,
      show b.1-a.1 = -(a.1-b.1) by ring]
    field_simp [(sub_pos.mpr edge.2.2.1).ne']
    ring
  exact (edge_roof edge m).symm

theorem next_arc {y : ℝ} (mem : a ∈ upperVertices S) (lt : axis east a.1 < axis east y)
    (span : InnerSpan (UpperChain S) y) : ∃ b, Arc east S a b := by
  have eq : ClippedChain S ∅ = upperVertices S := by
    simp [ClippedChain,upperVertices,clippedRegion]
  have bef : Wing.Before east a y := by
    cases east <;> simp [axis,Wing.Before] at lt ⊢
    · exact lt
    exact lt.le
  obtain ⟨b,_,arc⟩ := Wing.neighbor (T:=S) (H:=∅) (eq.symm ▸ mem) bef span
  unfold Wing.Arc at arc
  rw [eq] at arc
  exact ⟨_,arc⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
