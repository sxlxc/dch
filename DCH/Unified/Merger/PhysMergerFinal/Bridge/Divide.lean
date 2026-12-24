module
public import DCH.Unified.Merger.PhysMergerFinal.Bridge.Geometry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Filter MergerBands
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {h : Heap} {i j : ℕ} {d : Bool} {τ : PerturbCmp.Params}
open Set
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreBack LocalSearch
open MergerReplace.Search (model atAddr)
variable {A : Inputs} {g : Heap} {e : Point} {vs rest l r : List Loc}
  {F : Fence} {links : Links} {v : Loc} {y : Word}

open SymbolicBridgeSearch
open MergerReplace.Search (node)
open GuardWindowBridge Schedule
variable {S T : Finset Point} {L R : List Loc} {a c : Links} {Z : SymSep}

variable {u z : Loc} {k : ℕ} {X : ℝ}

def Left (vs l : List Loc) (k : ℕ) := ∃ tail, vs = l ++ tail ∧ before l = .ptr k
def Right (vs r : List Loc) (k : ℕ) := ∃ pre, vs = pre ++ r ∧ after r = .ptr k

structure Order (vs : List Loc) (τ : PerturbCmp.Params) (x : ℝ) (l r : List Loc) : Prop where
  lane : vs = l ++ r
  west : ∀ u ∈ l, (u.eval τ).1 < x
  east : ∀ u ∈ r, x < (u.eval τ).1

theorem divide (chain : ChainAt vs τ S) (mu : u ∈ vs) (mz : z ∈ vs)
    (edge : Adjacent (upperVertices S) (u.eval τ) (z.eval τ))
    (col : X ∈ Ioo (u.eval τ).1 (z.eval τ).1) :
    ∃ l r, Left vs l u.node ∧ Right vs r z.node ∧ Order vs τ X l r := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mu
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mz
  have lt : i < j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact lt
    · exact (lt_irrefl _ edge.2.2.1).elim
    exact (edge.2.2.1.asymm (chain.lt hj hi gt)).elim
  have eq : j = i+1 := by
    by_contra ne
    have next := chain.edge (i:=i) (by omega)
    exact (chain.lt (i:=i+1) (by omega) hj (by omega)).not_ge
      (edge.2.2.2 _ next.2.1 next.2.2.1)
  subst j
  have split := List.take_append_drop (i+1) vs
  have l : before (vs.take (i+1)) = .ptr vs[i].node := by
    simp [before,List.getLast?_take,hi,DCH.Unified.JoinDelete.optPtr]
  have r : after (vs.drop (i+1)) = .ptr vs[i+1].node := by
    simp [after,List.head?_drop,hj,DCH.Unified.JoinDelete.optPtr]
  refine ⟨_,_,⟨_,split.symm,l⟩,⟨_,split.symm,r⟩,split.symm,?_,?_⟩
  · intro v m
    obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
    rw [List.length_take] at hn
    rw [List.getElem_take]
    rcases (show n ≤ i by omega).eq_or_lt with rfl|lt
    · exact col.1
    exact (chain.lt (by omega) hi lt).trans col.1
  intro v m
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp m
  rw [List.length_drop] at hn
  rw [List.getElem_drop]
  cases n with
  | zero => exact col.2
  | succ => exact col.2.trans (chain.lt hj (by omega) (by omega))

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
