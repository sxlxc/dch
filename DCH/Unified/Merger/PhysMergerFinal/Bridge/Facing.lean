module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Front
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Wire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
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

open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
variable {div : Heap} {east : Bool} {item : Event}
  {eqn : EdgeEquality (oldInner w τ) (edited w τ) (family w τ)}
  {ask₀ : Exact.Query}

def EdgeOn (vs : List Loc) (τ : Params) (q v : Loc) (X : ℝ) :=
  ∃ l r, Left vs l q.node ∧ Right vs r v.node ∧ Order vs τ X l r

theorem first_side (ctx : Stage2Input τ (frontSource w.post))
    (m : q ∈ w.data.lane (!b)) (n : z ∈ w.data.lane (!b))
    (a : q.eval τ = eqn.l) (c : z.eval τ = eqn.r) :
    EdgeOn (w.data.lane (!b)) τ q z eqn.point.1 := by
  apply divide (ctx.chains _) m n
  · rw [a,c];exact eqn.edge
  rw [a,c];exact eqn.column

theorem second_side (ctx : Stage2Input τ (frontSource w.post))
    (m : q ∈ w.data.lane b) (n : z ∈ w.data.lane b)
    (adj : Adjacent (upperVertices (edited w τ)) (q.eval τ) (z.eval τ))
    (mark : eqn.point ∈ segment ℝ (q.eval τ) (z.eval τ))
    (other : EdgeEquality (edited w τ) (oldInner w τ) ∅)
    (same : other.point = eqn.point) :
    EdgeOn (w.data.lane b) τ q z eqn.point.1 := by
  obtain ⟨l,r⟩ := Prod.mk.inj (Ticket.matching_edges other adj (by rw [same];exact mark))
  apply divide (ctx.chains _) m n adj
  rw [l,r,←same];exact other.column

theorem choose_edges {g : Heap} {A : Inputs} {X : ℝ}
    (fst : EdgeOn (x.lane (!b)) τ ask₀.a ask₀.b X)
    (snd : EdgeOn (x.lane b) τ ask₀.c ask₀.d X)
    (ptr₁ : item.row 0 = .ptr (if east then ask₀.c else ask₀.a).node)
    (ptr₂ : item.row 1 = .ptr (if east then ask₀.b else ask₀.d).node)
    (divider : SymbolicBridgeSearch.SymSepRow g item.query.sep item.query.z)
    (active : ∀ v ∈ item.query.z.points, v ∈ activePool G)
    (shape : ∀ F : Fence, item.row 0 = .ptr F.l → item.row 1 = .ptr F.r → Seating item F)
    (den : item.query.z.denomNeZero τ)
    (inside : ∃ e ∈ A.equalities, X = e.1)
    (col : item.query.z.evalX τ = X) :
    ∃ d l r, Crossing x g G A item τ d l r := by
  subst X
  obtain ⟨l,r,ll,rr,o⟩ := fst
  obtain ⟨u,v,uu,vv,t⟩ := snd
  cases east
  · refine ⟨!b,l,v,⟨⟨_,ptr₁,ll⟩,⟨_,ptr₂,?_⟩⟩,divider,active,shape,den,inside,⟨_,o⟩,?_⟩
    · rw [Bool.not_not];exact vv
    rw [Bool.not_not];exact ⟨_,t⟩
  exact ⟨b,u,r,⟨⟨_,ptr₁,uu⟩,⟨_,ptr₂,rr⟩⟩,divider,active,shape,den,inside,⟨_,t⟩,⟨_,o⟩⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
