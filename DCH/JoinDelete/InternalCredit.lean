module

public import DCH.JoinDelete.Mark
import Mathlib.Tactic

/-! Additional internal-node credit for the movement from an internal child
to the extractor leaf. A hidden marked record costs nothing at a new join
level. During a raw traversal the strict descendants release credit even if
the current root has just exposed many tombstones. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Finset Merger

def Node.internalCredit {σ} (live : Point → Bool) : Node σ → ℤ
  | .leaf _ => 0
  | .fork a b _ _ => a.internalCredit live + b.internalCredit live +
      levelCredit live (a.store ∪ b.store)

def Node.belowCredit {σ} (live : Point → Bool) : Node σ → ℤ
  | .leaf _ => 0
  | .fork a b _ _ => a.internalCredit live + b.internalCredit live

def Node.proper {σ} : Node σ → Bool
  | .leaf _ => false
  | .fork .. => true

theorem Node.internalCredit_eq {σ} (live : Point → Bool) (a : Node σ) :
    a.internalCredit live = a.belowCredit live + if a.proper then levelCredit live a.store else 0 := by
  cases a <;> rfl

theorem Node.internalCredit_nonneg {σ} (live : Point → Bool) (a : Node σ) :
    0 ≤ a.internalCredit live := by
  induction a with
  | leaf _ => rfl
  | fork a b _ _ ha hb =>
    have := levelCredit_nonneg live (a.store ∪ b.store)
    simp only [Node.internalCredit]
    omega

theorem internalCredit_mark {σ} (a : Node σ) (live : Point → Bool) {p} (alive : live p = true) :
    a.internalCredit (markBit live p) ≤ a.internalCredit live := by
  induction a with
  | leaf _ => rfl
  | fork a b m loc ha hb =>
    simp only [Node.internalCredit,levelCredit_mark _ _ _ alive]
    split_ifs <;> omega

theorem internalCredit_join {σ} (a b : Node σ) (m loc n loc') (live : Point → Bool)
    (ha : ∀ q ∈ vertexFinset a.store, live q = true)
    (hb : ∀ q ∈ vertexFinset b.store, live q = true) :
    (Node.fork (.fork a b m loc) (.leaf []) n loc').internalCredit live ≤
      a.internalCredit live + b.internalCredit live +
        16*(((a.store ∪ b.store).filter fun p => live p = true).card : ℤ) := by
  have bound := levelCredit_visible_live live (a.store ∪ b.store) (fun q h =>
    (mem_union.mp (vertices_union_subset _ _ h)).elim (ha q) (hb q))
  simp only [Node.internalCredit,Node.store,List.toFinset_nil,union_empty,add_zero]
  omega

theorem Prunes.proper_eq {σ} {a b : Node σ} (h : Prunes a b) : b.proper = a.proper := by
  cases h <;> rfl

theorem CleanRemoval.level_drop {live S T p} (h : CleanRemoval live S T p) :
    levelCredit live T + 4 ≤ levelCredit live S := by
  have delta := levelCredit_remove h.removal h.visible
  have empty : ((newlyVisible S T).filter (fun q => !live q)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp [h.survivors q hq]
  simp only [deadCount,empty,List.length_nil,Nat.cast_zero,mul_zero,add_zero] at delta
  have nonneg : 0 ≤ liveCount live (newlyVisible S T) := Int.natCast_nonneg _
  omega

/-- At a fixed root the changed child executes a complete deletion.
The output of the current root may still contain marked points. -/
private def Descends {σ} (live : Point → Bool) (a b : TraversalState σ) : Prop :=
  Prunes a.tree b.tree ∧ b.tree.belowCredit live ≤ a.tree.belowCredit live

private theorem descends_trans {σ live} {a b c : TraversalState σ}
    (ab : Descends live a b) (bc : Descends live b c) : Descends live a c :=
  ⟨ab.1.trans bc.1,bc.2.trans ab.2⟩

private theorem clean_descends {σ} {step : PhysicalStep σ} {live a b ps acc out v d g}
    (one : ∀ a p b L, step a p b L → Descends live a b)
    (run : CleanRun step live a ps acc b out v d g) : Descends live a b := by
  induction run with
  | nil => exact ⟨.refl _,le_rfl⟩
  | keep _ _ i => exact i
  | drop _ raw _ _ i j => exact descends_trans (descends_trans (one _ _ _ _ raw) i) j

private theorem clean_internal {σ live} {a b : TraversalState σ} {p}
    (h : Descends live a b) (result : CleanRemoval live a.store b.store p) :
    b.tree.internalCredit live + (if a.tree.proper then 4 else 0) ≤ a.tree.internalCredit live := by
  rw [Node.internalCredit_eq,Node.internalCredit_eq,h.1.proper_eq]
  have delta := result.level_drop
  change levelCredit live b.tree.store + 4 ≤ levelCredit live a.tree.store at delta
  have below := h.2
  split_ifs <;> omega

@[simp] private theorem forkAt_below {σ} (live : Point → Bool) (d : Bool) (a b : Node σ) (m loc) :
    (forkAt d a b m loc).belowCredit live = a.internalCredit live + b.internalCredit live := by
  cases d <;> simp [forkAt,Node.belowCredit,add_comm]

private theorem visit_descends {σ ops live} {step : PhysicalStep σ} {a b p L}
    (one : ∀ a p b L, step a p b L → Descends live a b)
    (run : Visit ops live step a p b L) : Descends live a b := by
  refine ⟨run.prunes (fun _ _ _ _ raw => (one _ _ _ _ raw).1),?_⟩
  cases run with
  | leaf => exact le_rfl
  | up raw flush result _ _ _ =>
    have drop := clean_internal (descends_trans (one _ _ _ _ raw) (clean_descends one flush)) result
    simp only [forkAt_below]
    simp only at drop
    split_ifs at drop <;> omega

private theorem physical_descends {σ ops live} (h : ℕ) {a b : TraversalState σ} {p L}
    (run : physicalRun ops live h a p b L) : Descends live a b := by
  induction h generalizing a b p L with
  | zero => exact visit_descends (by simp) run
  | succ h ih => exact visit_descends (fun _ _ _ _ raw => ih raw) run

/-- Each vertex moved out of an internal child releases four further
units independently of its current live bit. -/
theorem BatchMove.internal_drop {σ ops live} {a b : TraversalState σ} {P}
    (run : BatchMove ops live a P b) (proper : a.tree.proper = true) :
    b.tree.internalCredit live + 4*(P.length : ℤ) ≤ a.tree.internalCredit live := by
  induction run with
  | nil => simp
  | cons raw flush result rest ih =>
    have sub := descends_trans (physical_descends _ raw)
      (clean_descends (fun _ _ _ _ step => physical_descends _ step) flush)
    have delta := clean_internal sub result
    have tail := ih (sub.1.proper_eq.trans proper)
    rw [ite_eq_left proper] at delta
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

end DCH.JoinDelete
