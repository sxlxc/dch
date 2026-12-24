module

public import DCH.Merger.Machine.BridgeNativeDepartures
public import DCH.Merger.FarBypass

/-! Directional protection for the exact window and pair lookup with
which the finite FindBridge program starts. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set BypassTable
open scoped Classical

/-- A saved pair in the direction of the initial search is crossed in
its strict interior only on the return walk after an overshoot. -/
theorem Plan.facing_entry {U V : Finset Point} {A : SearchChain U} {B : SearchChain V} {z} (p : Plan A B z)
    (j : Bypasses) (axis : Bool) {P : Finset Key} (table : j axis=lookup P) (sep : BypassTable.Separated P)
    {s t : ℕ} (member : (s,t)∈P) (hs : s < (if axis then B.length else A.length)) (ht : t < (if axis then B.length else A.length))
    (orient : if axis then s < t else t < s) {i} (moved : (axis,i)∈(p.execution j).result.departures)
    (interior : if axis then s < i ∧ i < t else t < i ∧ i < s) :
    if axis then s < p.gj ∧ p.gj < i else i < p.gi ∧ p.gi < s := by
  have obj : ∃ b : DirectedBypass (j axis), b.start=s ∧ b.stop=t ∧ b.forward=axis := by
    rw [table];exact ⟨makeBypass sep member axis orient,rfl,rfl,rfl⟩
  obtain ⟨b,src,dst,dir⟩ := obj
  let e := p.execution j
  have safe : b.Protected (if axis then e.start.right else e.start.left) (if axis then e.gj else e.gi) := by
    cases axis <;> simp only [e,Plan.execution,facing,DirectedBypass.Protected,src,dst,dir,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  have run := b.departures_after_contact A B p.left p.right j axis p.goal p.valid safe e.result_spec.1 i moved
  cases axis <;> simpa only [dir,src,dst,Bool.false_eq_true,ite_false,ite_true] using run (by simpa only [dir,src,dst] using interior)

/-- For a saved pair in the opposite direction, the initial tip is at
or beyond the old target. When the new contact is on that side too, every
departure remains there. -/
theorem Plan.far_side {U V : Finset Point} {A : SearchChain U} {B : SearchChain V} {z} (p : Plan A B z)
    (j : Bypasses) (axis : Bool) {P : Finset Key} (table : j axis=lookup P) (sep : BypassTable.Separated P)
    {s t : ℕ} (member : (s,t)∈P) (ht : t < (if axis then B.length else A.length))
    (orient : if axis then t < s else s < t) (goal : if axis then p.gj ≤ t else t ≤ p.gi)
    {i} (moved : (axis,i)∈(p.execution j).result.departures) : if axis then i ≤ t else t ≤ i := by
  let e := p.execution j
  have init : Far (!axis) t (if axis then e.start.right else e.start.left).atIndex := by
    cases axis <;> simp only [Far,e,Plan.execution,facing,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  have beyond : Far (!axis) t (if axis then p.gj else p.gi) := by cases axis <;> exact goal
  have ord : if !axis then s < t else t < s := by cases axis <;> exact orient
  have bound := far_departures A B p.left p.right j axis table sep member (!axis) ord p.goal p.valid init beyond e.result_spec.1 i moved
  cases axis <;> exact bound

theorem chainL_contains {S : Finset Point} {a q : Point} (mem : q∈upperVertices S) (before : q.1 ≤ a.1) :
    ∃ i < (chainL S a).length,((chainL S a).node i).point=q :=
  (chainL S a).all q (((cut_chain S _).vertices _).mp (show q∈cutL S a by simp [cutL,cutVertices,mem,before]))

theorem chainR_contains {S : Finset Point} {a q : Point} (mem : q∈upperVertices S) (after_ : a.1 ≤ q.1) :
    ∃ i < (chainR S a).length,((chainR S a).node i).point=q :=
  (chainR S a).all q (((cut_chain S _).vertices _).mp (show q∈cutR S a by simp [cutR,cutVertices,mem,after_]))

theorem chainL_member {S a i} (hi : i < (chainL S a).length) :
    ((chainL S a).node i).point∈upperVertices S ∧ ((chainL S a).node i).point.1 ≤ a.1 := by
  have mem := upperVertices_subset _ ((chainL S a).valid i hi).vertex
  change _∈(cutL S a).toFinset at mem
  simpa only [cutL,cutVertices,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_upperChain] using mem

theorem chainR_member {S a i} (hi : i < (chainR S a).length) :
    ((chainR S a).node i).point∈upperVertices S ∧ a.1 ≤ ((chainR S a).node i).point.1 := by
  have mem := upperVertices_subset _ ((chainR S a).valid i hi).vertex
  change _∈(cutR S a).toFinset at mem
  simpa only [cutR,cutVertices,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_upperChain] using mem

end DCH.Merger.Physical.BridgeCode
