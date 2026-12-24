module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactBegin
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
variable {S T : Finset Point} {H : Finset Shortcut}
  {W : EdgeWindows S T} {lo x hi : ℝ} {e g : EdgeEquality S T H}
  {xs ys : List Loc} {out : Point → Loc} {w : Loc}

def Opposite (S T U : Finset Point) :=
  GeneralPosition (S ∪ T : Finset Point) ∧ Disjoint S T ∧ upperVertices U ⊆ (T : Set Point)

theorem Opposite.miss {U : Finset Point} (opp : Opposite S T U)
    (e : EdgeEquality S T H) (on : e.point.2 = roof (UpperChain U) e.point.1) :
    ∀ z ∈ upperVertices U, z.1 ≠ e.point.1 := by
  intro z mz eq
  have h := RoofSite.vertex_height mz
  rw [eq,←on] at h
  have p : e.point ∈ T := (Prod.ext eq h : z = e.point) ▸ opp.2.2 mz
  exact no_partner_boundary (S:=T) (T:=S) (by rw [Finset.union_comm];exact opp.1) p
    (Finset.disjoint_left.mp opp.2.1.symm p) e.front

theorem start_outer (found : Wing.Found true T ∅ τ out w s)
    (path : Wing.RawPath true T τ f out) (opp : Opposite S T T)
    (inner : w.eval τ ∈ upperVertices S) (ptr : bankRegs s 6 = .ptr w.cache) (dir : Bool) :
    ∃ a b, Starts dir T (w.eval τ).1 a b ∧ Bracket s dir w (out a) (out b) := by
  obtain ⟨a,b,adj,br,l,r⟩ := found
  have eq := raw_chain T
  have lo := br.left
  have hi := br.right
  rw [path.eval _ adj.1] at lo
  rw [path.eval _ adj.2.1] at hi
  rw [eq] at adj
  have strict : a.1 < (w.eval τ).1 := by
    apply lt_of_le_of_ne lo
    intro hx
    have ma := opp.2.2 adj.1
    have mw := upperVertices_subset _ inner
    have same := opp.1.columns (Finset.mem_union_right S ma) (Finset.mem_union_left T mw) hx
    exact Finset.disjoint_left.mp opp.2.1 mw (same ▸ ma)
  cases dir
  · exact ⟨b,a,⟨adj,neg_le_neg hi.le,neg_lt_neg strict⟩,ptr,r,l⟩
  exact ⟨a,b,⟨adj,lo,hi⟩,ptr,l,r⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
