module

public import DCH.JoinDelete.MergerOutput
public import DCH.Merger.Machine.RetireSource
import Mathlib.Tactic

/-! The parent recreation at the end of CheckExtractor (§3.2). After the
recursive removals, the old outer hull is the new extractor. Its points
and the remaining child's upper chain are supplied as physical lists. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical
open PointerMachine FingerTree.Code Merger.Physical Finset
open scoped Classical

private theorem disjoint_shells (d : Directory) (h : Storage) {S T : Finset Point} {A B : List Cell}
    (lhs : JoinVisibility.HullList d h S A) (rhs : JoinVisibility.HullList d h T B) (sep : Disjoint S T) :
    (SharedHandle.Alignment.addresses A B).Nodup := by
  rw [SharedHandle.Alignment.addresses,List.map_append,List.nodup_append]
  refine ⟨lhs.chain.nodup,rhs.chain.nodup,?_⟩
  intro i hi j hj eq
  obtain ⟨a,ha,ai⟩ := List.mem_map.mp hi
  obtain ⟨b,hb,bj⟩ := List.mem_map.mp hj
  have pt := SourceSplice.shell_same (SourceSplice.Chain.hasPayload lhs.chain ha)
    (SourceSplice.Chain.hasPayload rhs.chain hb) (ai.trans (eq.trans bj.symm))
  have left : a.point ∈ UpperChain S := lhs.points ▸ List.mem_map_of_mem (f:=Cell.point) ha
  have right : b.point ∈ UpperChain T := rhs.points ▸ List.mem_map_of_mem (f:=Cell.point) hb
  exact disjoint_left.mp sep (upperVertices_subset _ (mem_upperChain.mp left))
    (pt ▸ upperVertices_subset _ (mem_upperChain.mp right))

set_option maxRecDepth 8192 in
/-- The hypotheses about `after` are the shrinkage and exclusion conclusions
of the move batch. Time for the physical parent call is charged to the moved
points and the newly exposed child vertices in that batch. -/
theorem recreate_after_move (m : Memory) (d : Directory) (C X after : Finset Point)
    (old : Disjoint C X) (visible : X ⊆ vertexFinset (C ∪ X)) (needed : needsExtraction C X)
    (sub : after ⊆ C) (excluded : Disjoint after (vertexFinset C ∩ vertexFinset (C ∪ X)))
    (child extractor : List Cell) (left : JoinVisibility.HullList d m.heap after child)
    (right : JoinVisibility.HullList d m.heap (C ∪ X) extractor)
    (lhs : m.regs 0 = head child) (rhs : m.regs 1 = head extractor) :
    let V := vertexFinset (C ∪ X)
    let moved := vertexFinset C ∩ V
    let budget := 3*moved.card + (newlyVisible C after).length
    Disjoint after V ∧ V ⊆ vertexFinset (after ∪ V) ∧
    2*(vertexFinset (after ∪ V)).card ≤ (vertexFinset after).card + 3*V.card ∧
    ∃ (n retained : Memory) (out : List Cell) (dir l r : ℕ) (es : List SharedHandle.Alignment.Item),
    ∃ call : (withCode MergerOutput.code).Call ⟨MergerOutput.start,m.regs,m.heap⟩ ⟨MergerOutput.finish,n.regs,n.heap⟩,
      call.time ≤ 119*budget+99 ∧ call.space ≤ m.heap.keys.card+2*budget+3 ∧
      SharedHandle.Creation.Ready retained (inputsAt false after V) dir l r child extractor es ∧
      Extends retained.heap n.heap ∧ n.regs 0 = head out ∧ JoinVisibility.HullList d n.heap (C ∪ X) out ∧
      ∀ c ∈ out, FingerTree.Code.read n.heap c.addr 3 = some (.ptr (SharedHandle.Alignment.locate es c.point)) := by
  let V := vertexFinset (C ∪ X)
  let P := vertexFinset C ∩ V
  have split : X ∪ P = V := (extract_relocate C X old visible).2.1
  have sep : Disjoint after V := split ▸ disjoint_union_right.mpr ⟨old.mono_left sub,excluded⟩
  have narrow : after ∪ V ⊆ C ∪ X := union_subset (sub.trans subset_union_left)
    (fun _ hv => upperVertices_subset _ (mem_vertexFinset.mp hv))
  have cl := closure_eq_of_vertices_live narrow (show vertexFinset (C ∪ X) ⊆ after ∪ V from subset_union_right)
  have verts : vertexFinset (after ∪ V) = V := by ext p; simp only [mem_vertexFinset,V,upperVertices,cl]
  have sameChain : UpperChain (after ∪ V) = UpperChain (C ∪ X) := by unfold UpperChain; rw [verts]
  have input : JoinVisibility.HullList d m.heap V extractor := ⟨right.chain,
    right.points.trans (upperChain_vertices _).symm,right.handles⟩
  obtain ⟨n,out,retained,dir,l,r,es,call,time,space,ready,ext,head_,chain,locators⟩ :=
    MergerOutput.create_chain m d after V child extractor left input lhs rhs (disjoint_shells d _ left input sep)
  have childSize : child.length = (vertexFinset after).card := by simpa [chain_length] using congrArg List.length left.points
  have outerSize : extractor.length = V.card := by simpa [V,chain_length] using congrArg List.length right.points
  have charge := extractor_rebuild_charge C X after old visible needed
  change (X ∪ P).card + (vertexFinset after).card < 3*P.card+(vertexFinset after \ (vertexFinset C \ P)).card at charge
  have arrived : vertexFinset after \ (vertexFinset C \ P) = vertexFinset after \ vertexFinset C := by
    ext p
    have miss : p ∈ vertexFinset after → p ∉ P := fun hv =>
      disjoint_left.mp excluded (upperVertices_subset _ (mem_vertexFinset.mp hv))
    simp only [mem_sdiff]; tauto
  rw [split,arrived,←newlyVisible_length,←childSize,←outerSize] at charge
  dsimp only
  change Disjoint after V ∧ V ⊆ vertexFinset (after ∪ V) ∧ _
  refine ⟨sep,verts.ge,?_,n,retained,out,dir,l,r,es,call,?_,?_,ready,ext,head_,
    ⟨chain.chain,chain.points.trans sameChain,chain.handles⟩,locators⟩
  · change 2*(vertexFinset (after ∪ V)).card ≤ (vertexFinset after).card+3*V.card
    rw [verts]; omega
  · change call.time ≤ 119*(3*P.card+(newlyVisible C after).length)+99
    omega
  · change call.space ≤ m.heap.keys.card+2*(3*P.card+(newlyVisible C after).length)+3
    omega

end DCH.JoinDelete.Physical
