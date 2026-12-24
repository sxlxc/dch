module

public import DCH.JoinDelete.ExtractorOutside
import Mathlib.Tactic

/-! The call at an ordinary fork. A newly exposed child point must have a stable base separate from the parent’s private headers. The other hypotheses of mixed Replace follow from subtree disjointness and the child's actual deletion. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation

variable {S T U : Finset Point} {live : Point → Bool}

def PreparedCall (D : Physical.Directory) (S : Finset Point)
    (h : Storage) (dir : ℕ) (s : Cache) (I : Inputs) (loc : LocatorTable) : Prop :=
  layout s I loc ∧ ∃l r A B,Stored D dir l r A B I loc.locate h ∧
    ∀q∈S,q∉UpperChain S → D.base q∉[dir,l,r]

theorem prepared_leaf (ready : Paired D dir h s I loc) (S : Finset Point) :
    PreparedCall D (vertexFinset S) h dir s I loc := by
  obtain ⟨ok,l,r,A,B,before⟩ := ready
  refine ⟨ok,l,r,A,B,before,fun q hq bad => False.elim (bad ?_)⟩
  rw [upperChain_vertices]
  exact mem_upperChain.mpr (mem_vertexFinset.mp hq)

theorem at_parent (side : Bool)
    (pair : PreparedCall D S u.heap dir s (inputsAt side S U) loc)
    (first : Handle.firstPass (inputsAt side S U)≤s.reserve)
    (separate : Disjoint S U) (hit : p∈UpperChain (S∪U)) (owns : p∈S)
    (del : Removal live S T p) (arg : u.reg 0=.ptr (loc.locate p))
    (root : u.reg 9=.ptr dir) (packet : Packet D u.heap (newlyVisible S T) (u.reg 1)) :
    ∃t ans next,Response Zig.algorithm D dir u t s (inputsAt side S U) loc side p
      (newlyVisible S T) ans next ∧ Protected u t dir (inputsAt side S U)
        ((inputsAt side S U).replace side p (newlyVisible S T)) ∧
      u.size+2*(newlyVisible S T).length+ans.output.length ≤ u.size+3*S.card+U.card := by
  obtain ⟨ok,l,r,A,B,before,safe⟩ := pair
  obtain ⟨legal,update⟩ := del.legal_call side hit owns
  have away : p∉(inputsAt side S U).side (!side) := by
    have no : p∉UpperChain U := fun h => Finset.disjoint_left.mp separate owns
      (upperVertices_subset _ (mem_upperChain.mp h))
    cases side <;> exact no
  have dis : exclusive ((inputsAt side S U).replace side p (newlyVisible S T)) := by
    rw [update];exact disjoint_sources side (separate.mono_left del.subset)
  have priv (q) (h : q∈newlyVisible S T) : D.base q∉[dir,l,r] := by
    obtain ⟨hq,no⟩ := List.mem_filter.mp h
    exact safe _ (del.subset (upperVertices_subset _ (mem_upperChain.mp hq))) (of_decide_eq_true no)
  obtain ⟨t,ans,next,op,guard⟩ := mixed_protected ok before arg root packet legal away dis priv first
  refine ⟨t,ans,next,op,guard,?_⟩
  have length (X Y : Finset Point) : (newlyVisible X Y).length≤Y.card := by
    rw [newlyVisible_length]
    exact Finset.card_le_card (fun _ h => upperVertices_subset _ (mem_vertexFinset.mp (Finset.mem_sdiff.mp h).1))
  rw [op.ordered,List.length_map,update,Inputs.report,inputsAt_visible,inputsAt_visible]
  have child := length S T
  have reports := length (S∪U) (T∪U)
  have size := Finset.card_le_card del.subset
  have total := Finset.card_union_le T U
  unfold newlyVisible at *
  omega

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
