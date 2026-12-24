module
public import DCH.Unified.Merger.DisjointCoreCreate.Mixed
public import DCH.Merger.Machine.BridgePartnerCover
public import DCH.Merger.Machine.BridgeRequestEvent
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.Merger.Physical.BridgeCode Set Rim Overlay
namespace Bridge

variable {S T : Finset Point} {l r a b x y : Point}

theorem event (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T) :
    ∃ a b, BridgeEvent S T l r a b := by
  rcases tag_cover gp dis edge ls rt with ⟨z,g,span⟩|⟨a,b,ev,_⟩
  · rcases assigned_facing gp dis g edge span with ⟨_,_,ev⟩|⟨wrong,_⟩
    · exact ev
    exact (Finset.disjoint_left.mp dis ls wrong).elim
  exact ⟨a,b,ev⟩

def Proper (S T : Finset Point) (l r a b : Point) :=
  ∃ u v e : Point, Adjacent (upperVertices S) a u ∧ Adjacent (upperVertices T) v b ∧
    e.1 ∈ Ioo a.1 u.1 ∧ e.1 ∈ Ioo v.1 b.1 ∧
    e.2 = edgeHeight a u e.1 ∧ e.2 = edgeHeight v b e.1 ∧
    edgeSlope a u < edgeSlope v b ∧ e.1 ∈ Ioo l.1 r.1

theorem west (n : Nested S T x y) (ev : BridgeEvent S T l r a b) :
    Proper S T l r a b := by
  obtain ⟨z,mz,lt⟩ := (interior_iff_roof.mp n.high).1.2
  have top := upperVertices_subset _ (mem_upperChain.mp mz)
  cases ev with
  | transverse u v e au vb xa xb ya yb ord span =>
    exact ⟨u,v,e,au,vb,xa,xb,ya,yb,ord,span⟩
  | leftRay u au inside bv above first span =>
    have eq := upperVertex_x_injective n.left bv
      ((n.lower b (upperVertices_subset _ bv)).antisymm (first x (upperVertices_subset _ n.left)))
    exact (above (eq ▸ interior_subset n.low)).elim
  | rightRay v vb inside av above last span =>
    exact (inside.2.not_ge ((n.upper b (upperVertices_subset _ vb.2.1)).trans
      (lt.le.trans (last z top)))).elim
  | gap av bv apart last first =>
    exact (apart.not_ge ((n.upper b (upperVertices_subset _ bv)).trans
      (lt.le.trans (last z top)))).elim

theorem east (n : Nested S T x y) (ev : BridgeEvent T S l r a b) :
    Proper T S l r a b := by
  obtain ⟨z,mz,lt⟩ := (interior_iff_roof.mp n.low).1.1
  have bot := upperVertices_subset _ (mem_upperChain.mp mz)
  cases ev with
  | transverse u v e au vb xa xb ya yb ord span =>
    exact ⟨u,v,e,au,vb,xa,xb,ya,yb,ord,span⟩
  | leftRay u au inside bv above first span =>
    exact (inside.1.not_ge ((first z bot).trans
      (lt.le.trans (n.lower a (upperVertices_subset _ au.1))))).elim
  | rightRay v vb inside av above last span =>
    have eq := upperVertex_x_injective n.right av
      ((last y (upperVertices_subset _ n.right)).antisymm (n.upper a (upperVertices_subset _ av)))
    exact (above (eq ▸ interior_subset n.high)).elim
  | gap av bv apart last first =>
    exact (apart.not_ge ((first z bot).trans
      (lt.le.trans (n.lower a (upperVertices_subset _ av))))).elim

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
