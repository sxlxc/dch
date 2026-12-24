module

public import DCH.Unified.Merger.CertRefine.SymbolicHull
public import DCH.Unified.Merger.CertRefine.Create
public import DCH.Merger.InitialDirectional
public import DCH.Merger.SourceTags
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open DCH.Merger DCH.Merger.Physical DCH.Merger.Seeding PerturbCmp Filter
open DCH.JoinDelete.Physical (Directory)
open PointerMachine HeapFrame
open scoped Classical

namespace PerturbBridge

def Seeded (I : Inputs) (budget : ℕ) : Prop :=
  ∃ (ok : I.Legal) (a : Directional I.left I.right ok.1) (b : Directional I.right I.left ok.2),
    a.Runs ∧ a.Correct ∧ b.Runs ∧ b.Correct ∧
    a.work + a.energy + seedBank a.last +
    (b.work + b.energy + seedBank b.last) ≤ budget

/-- Includes the eight padding occurrences in the initialization charge. -/
theorem seeded {I : Inputs} (legal : I.Legal) :
    ∀ᶠ t in levels, Seeded (evaluated t I) (404 * (9 + I.left.length + I.right.length)) ∧
      (hull I).map (TaggedPoint.eval t) = (evaluated t I).visible ∧ decode (hull I) = I.visible := by
  filter_upwards [supported I.points,(hull_certificate legal (Finset.Subset.refl _)).2]
    with t ht vis
  obtain ⟨hs,C,hc⟩ := ht
  let J := evaluated t I
  have sub := Tie.confined (Tie.guards t.1) (I:=I) (Finset.Subset.refl _)
  have good := hs.legal (Finset.Subset.refl _) legal
  have ok : J.Legal := by rw [show J = _ from paint t I C hc]; exact C.legal sub good _
  have gp : GeneralPosition J.points := by
    rw [show J = _ from paint t I C hc]; exact C.gp sub good _
  have dis : Disjoint J.left.toFinset J.right.toFinset := by
    rw [show J = _ from paint t I C hc]; exact C.disjoint sub _
  have swap : (Inputs.mk J.right J.left).Legal := ⟨ok.2,ok.1⟩
  obtain ⟨a,ra,ca⟩ := Directional.build (A:=J.left) (B:=J.right) ok gp dis
  obtain ⟨b,rb,cb⟩ := Directional.build swap (by rw [Finset.union_comm]; exact gp) dis.symm
  refine ⟨⟨ok,a,b,ra,ca,rb,cb,?_⟩,vis,hull_visible legal⟩
  have x := ca.cost
  have y := cb.cost
  have l : J.left.length = I.left.length + 4 := by simp [J,evaluated,west,wrap]
  have r : J.right.length = I.right.length + 4 := by simp [J,evaluated,east,wrap]
  omega

end PerturbBridge

/-- Recover incoming mixed edges from the actual three threads, respecting
the shared-coordinate convention of the public merger. -/
def mixed (out A B : List Cell) :=
  bridgesFrom none (annotate (out.map Cell.point) (A.map Cell.point) (B.map Cell.point)).1

theorem CoreRep.bridges {d : Directory} {root : ℕ} {I : Inputs} {loc : LocatorTable}
    {owned : Rows 10} (rep : CoreRep d root I loc owned) (legal : I.Legal) :
    ∃ A B out a b, Loaded d I A B a ∧ Changed a b ∧ Copy.Source owned (.report 5) out ∧
      out.map Cell.point = PerturbBridge.decode (PerturbBridge.hull I) ∧
      mixed out A B = (initialBridges I.left I.right).1 ∧
      (initialBridges I.left I.right).2 ≤ 16*(I.left.length+I.right.length) ∧
      ∀ p q, (p,q) ∈ mixed out A B ↔
        Adjacent (upperVertices I.points) p q ∧ p ∉ I.side (chooseSide I q) := by
  obtain ⟨A,B,out,a,b,load,chg,_,vis,_,_,_,src⟩ := rep.graph
  have eq : (staticUnion I.left I.right).1 = I.visible :=
    staticUnion_correct _ _ (legal.1 ▸ (upperChain_increasing _).imp fun lt => lt.le)
      (legal.2 ▸ (upperChain_increasing _).imp fun lt => lt.le)
  have edges : mixed out A B = (initialBridges I.left I.right).1 := by
    simp only [mixed,load.info.1,load.info.2.1,vis,initialBridges,eq]
  refine ⟨A,B,out,a,b,load,chg,src,vis.trans (PerturbBridge.hull_visible legal).symm,
    edges,initialBridges_linear I legal,?_⟩
  rw [edges]
  exact initialBridges_correct I legal

end DCH.Unified.Merger.CertRefine
