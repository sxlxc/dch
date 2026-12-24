module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactResult
import Mathlib.Tactic

/-! Starting and terminal edges of a directed scan over the two live lanes. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

/-- At a vertex the terminal edge is the one approached by the scan. -/
def Ends (east : Bool) (S : Finset Point) (y : ℝ) (a b : Point) :=
  Arc east S a b ∧ axis east a.1 < axis east y ∧ axis east y ≤ axis east b.1

/-- The first road is the stationary lane and the second is the edited lane.
The terminal far vertices are needed only if both endpoints are inverted. -/
structure Input (f : Heap) (east : Bool) (τ : Params) (xs ys : List Loc)
    (S T : Finset Point) (x y : ℝ) (s : State) : Prop where
  signs : Signs τ xs ys
  top : ∀ v ∈ xs, TaggedPointRow f v.cache v.point
  bottom : ∀ v ∈ ys, TaggedPointRow f v.cache v.point
  opp : Opposite S T T
  inc : CertRefine.Seed.Contains f s.heap
  width : axis east x < axis east y
  inverted : roof (UpperChain T) x < roof (UpperChain S) x
  stop : bankRegs s 14 = .nil ↔ roof (UpperChain T) y < roof (UpperChain S) y
  inner : InnerSpan (UpperChain S) y
  outer : InnerSpan (UpperChain T) y
  lanes : ∃ loc out : Point → Loc,
    Road true f east τ xs S loc ∧ Road false f east τ ys T out ∧
    ∃ a b c d, Starts east S x a b ∧ Starts east T x c d ∧ At s ⟨loc a,loc b,out c,out d⟩ ∧
      (bankRegs s 14 = .nil → ∃ l r u v, Ends east S y l r ∧ Ends east T y u v ∧
        bankRegs s 10 = .ptr (loc r).cache ∧ bankRegs s 11 = .ptr (out v).cache)

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
