module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Owner
public import DCH.Merger.BridgePolarity
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open SpineFront.Lineage
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {mid : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out}
variable {q z : Loc} {d dir : Bool} {τ : Params} {o : OwnerRec} {i j : ℕ} {x : Data}
open Set
open Launch (oldInner edited family)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {S T U V : Finset Point} {l r a c e : Point}

theorem protect (old : BridgeEvent S T l r a c)
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r)
    (ls : l ∈ S) (rt : r ∈ T) (lu : l ∈ U) (rv : r ∈ V)
    (left : upperClosure U ⊆ upperClosure S) (right : upperClosure V ⊆ upperClosure T)
    (ue : e ∈ upperHull U) (ve : e ∈ upperHull V) :
    (a ∈ U → e.1 ∉ Ioo (min a.1 l.1) (max a.1 l.1)) ∧
    (c ∈ V → e.1 ∉ Ioo (min c.1 r.1) (max c.1 r.1)) := by
  obtain ⟨_,_,la,ac,cr,out₁,out₂⟩ := old.sources edge ls rt
  have support (p : Point) (hp : p ∈ upperClosure (S ∪ T : Finset Point)) :
      dual l (edgeSlope l r) ≤ dual p (edgeSlope l r) :=
    (le_edgeHeight_iff _ _ _).mp (upperEdge_support edge _ hp)
  have west (p : Point) (hp : p ∈ U) : dual l (edgeSlope l r) ≤ dual p (edgeSlope l r) :=
    support p ((upperClosure_mono (show (S : Set Point) ⊆ ↑(S ∪ T : Finset Point)
      from Finset.subset_union_left)) (left (subset_upperClosure _ hp)))
  have east (p : Point) (hp : p ∈ V) : dual r (edgeSlope l r) ≤ dual p (edgeSlope l r) :=
    (dual_eq_slope edge.2.2.1).symm.trans_le (support p ((upperClosure_mono
      (show (T : Set Point) ⊆ ↑(S ∪ T : Finset Point) from Finset.subset_union_right))
      (right (subset_upperClosure _ hp))))
  constructor
  · intro ma
    exact no_equality_in_protected_arc lu rv (subset_upperClosure _ ma) (fun h => out₁ (right h))
      west east ((uIcc_of_ge edge.2.2.1.le) ▸ ⟨la,ac.le.trans cr⟩) Subset.rfl ue ve
  intro mc
  exact no_equality_in_protected_arc rv lu (subset_upperClosure _ mc) (fun h => out₂ (left h))
    east west ((uIcc_of_le edge.2.2.1.le) ▸ ⟨la.trans ac.le,cr⟩) Subset.rfl ve ue

abbrev side (A : Inputs) (b : Bool) := (A.side b).toFinset

theorem hull_of_side {A : Inputs} (me : e ∈ A.equalities) (d : Bool) :
    e ∈ upperHull (side A d) := by cases d;exact me.1;exact me.2

theorem union_sides (A : Inputs) {d g : Bool} (ne : g = !d) : side A d ∪ side A g = A.points := by
  rw [ne]
  cases d <;> simp [side,Inputs.side,Inputs.points,Finset.union_comm]

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
