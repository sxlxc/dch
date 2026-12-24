module

public import DCH.JoinDelete.Cascade
import Mathlib.Tactic

/-! An occurrence at an internal Join--Delete node. The direction of a
child determines which public Replace operation the node must call. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete
open Merger Finset

theorem Removal.union {live S T p} (del : Removal live S T p) {R : Finset Point}
    (other : p ∉ R) : Removal live (S ∪ R) (T ∪ R) p := by
  refine ⟨union_subset_union_left del.subset,fun h => (mem_union.mp h).elim del.absent other,?_⟩
  intro q hq ne alive
  rcases mem_union.mp hq with hS | hR
  · refine mem_union_left _ (del.preserve q hS ne (alive.imp_right ?_))
    exact visible_in_child subset_union_left hS
  · exact mem_union_right _ hR

/-- Recover the precise report after flushing newly surfaced tombstones.
The previously unaffected prefix and suffix may themselves contain
marked records at an internal node. -/
theorem Removal.after_clean {live S T U p} (del : Removal live S T p)
    {A B R : List Point} (before : UpperChain S = A ++ p :: B)
    (after : UpperChain U = A ++ R ++ B) (sub : U ⊆ T)
    (keep : ∀ q ∈ T, live q = true → q ∈ U) :
    Removal live S U p ∧ R = newlyVisible S U := by
  have d : Removal live S U p := by
    refine ⟨sub.trans del.subset,fun h => del.absent (sub h),?_⟩
    intro q hq ne hor
    rcases hor with alive | visible
    · exact keep q (del.preserve q hq ne (.inl alive)) alive
    · have hv := mem_upperChain.mpr (mem_vertexFinset.mp visible)
      rw [before] at hv
      have hmem : q ∈ UpperChain U := by
        rw [after]
        simpa only [List.mem_append,List.mem_cons,ne,false_or] using
          (show (q ∈ A ∨ q ∈ R) ∨ q ∈ B from
            (List.mem_append.mp hv).elim (fun h => .inl (.inl h))
              (fun h => .inr ((List.mem_cons.mp h).resolve_left ne)))
      exact upperVertices_subset _ (mem_upperChain.mp hmem)
  have eq := after.symm.trans (d.splice before)
  exact ⟨d,List.append_cancel_left (List.append_cancel_right eq)⟩

/-- The first set is the changing child. The Boolean is its physical side. -/
def inputsAt (right : Bool) (S R : Finset Point) : Inputs :=
  if right then ⟨UpperChain R,UpperChain S⟩ else ⟨UpperChain S,UpperChain R⟩

@[simp] theorem inputsAt_visible (d : Bool) (S R : Finset Point) :
    (inputsAt d S R).visible = UpperChain (S ∪ R) := by
  cases d <;> simp [inputsAt,Inputs.visible,Inputs.points,child_hulls,union_comm]

theorem Removal.legal_call {live S T p} (change : Removal live S T p) (d : Bool)
    {R : Finset Point} (hit : p ∈ UpperChain (S ∪ R)) (present : p ∈ S) :
    let I := inputsAt d S R
    let L := newlyVisible S T
    LegalReplace I d p L ∧ I.replace d p L = inputsAt d T R := by
  have h := parent_call (T := T) hit present change.absent (upperClosure_mono change.subset)
    (fun q hq ne => change.preserve q (upperVertices_subset _ (mem_vertexFinset.mp hq)) ne (.inr hq))
  obtain ⟨legal,rep,_⟩ := h
  cases d with
  | false => exact ⟨legal,rep⟩
  | true =>
    have side : Merger.splice p (newlyVisible S T) (UpperChain S) = UpperChain T :=
      congrArg Inputs.left rep
    have eq : (inputsAt true S R).replace true p (newlyVisible S T) = inputsAt true T R := by
      simp [inputsAt,Inputs.replace,Inputs.write,Inputs.side,side]
    refine ⟨⟨legal.present,by simpa using hit,?_,?_⟩,eq⟩
    · rw [eq]
      simp [inputsAt,Inputs.Legal]
    · exact legal.shrinking

/-- The tree of individual mergers. Extractor leaves and singleton
leaves use the same ordered-chain representation at this stage. -/
inductive Node (σ : Type)
  | leaf (points : List Point)
  | fork (left right : Node σ) (cache : σ) (loc : LocatorTable)

def Node.store {σ} : Node σ → Finset Point
  | .leaf L => L.toFinset
  | .fork l r _ _ => l.store ∪ r.store

def Node.height {σ} : Node σ → ℕ
  | .leaf _ => 0
  | .fork l r _ _ => max l.height r.height + 1

def Node.Valid {σ} (rep : σ → Inputs → LocatorTable → Prop) : Node σ → Prop
  | .leaf L => L = UpperChain L.toFinset
  | .fork l r s loc => l.Valid rep ∧ r.Valid rep ∧ Disjoint l.store r.store ∧
    rep s (inputsAt false l.store r.store) loc

def forkAt {σ} (d : Bool) (child sibling : Node σ) (s : σ) (loc : LocatorTable) : Node σ :=
  if d then .fork sibling child s loc else .fork child sibling s loc

@[simp] theorem forkAt_store {σ} (d : Bool) (c r : Node σ) (s : σ) (loc) :
    (forkAt d c r s loc).store = c.store ∪ r.store := by
  cases d <;> simp [forkAt,Node.store,union_comm]

@[simp] theorem forkAt_height {σ} (d : Bool) (c r : Node σ) (s : σ) (loc) :
    (forkAt d c r s loc).height = max c.height r.height + 1 := by
  cases d <;> simp [forkAt,Node.height,max_comm]

theorem forkAt_valid {σ} (d : Bool) (c r : Node σ) (s : σ) (loc rep) :
    (forkAt d c r s loc).Valid rep ↔ c.Valid rep ∧ r.Valid rep ∧
      Disjoint c.store r.store ∧ rep s (inputsAt d c.store r.store) loc := by
  cases d <;> simp [forkAt,Node.Valid,inputsAt,disjoint_comm,and_left_comm]

end DCH.JoinDelete
