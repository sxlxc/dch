module
public import DCH.Unified.Merger.DisjointCore.Graph
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open FingerTree.Code.Flow

private theorem one_row {M : PointerMachine} {s t : M.State} (run : M.step s = some t) :
    ∃ i, ∀ j, j ≠ i → t.heap.lookup j = s.heap.lookup j := by
  obtain ⟨pc,reg,heap⟩ := s
  cases op : M.code pc with
  | halt => simp [step,op] at run
  | clear _ _ | constant _ _ _ | copy _ _ _ | equal _ _ _ _ =>
    simp [step,op] at run
    subst t
    exact ⟨0,fun _ _ => rfl⟩
  | arithmetic _ x y _ _ | less x y _ _ =>
    cases hx : reg x <;> cases hy : reg y <;> simp [step,op,hx,hy] at run
    subst t
    exact ⟨0,fun _ _ => rfl⟩
  | alloc _ _ =>
    simp [step,op] at run
    subst t
    exact ⟨_,fun _ ne => Finmap.lookup_insert_of_ne _ ne⟩
  | read p _ _ _ | write p _ _ _ =>
    cases hp : reg p with
    | nil | scalar => simp [step,op,hp] at run
    | ptr i =>
      cases lk : heap.lookup i <;> simp [step,op,hp,lk] at run
      subst t
      first | exact ⟨i,fun _ _ => rfl⟩ | exact ⟨i,fun _ ne => Finmap.lookup_insert_of_ne _ ne⟩
  | release p _ =>
    cases hp : reg p with
    | nil | scalar => simp [step,op,hp] at run
    | ptr i =>
      by_cases live : i ∈ heap <;> simp [step,op,hp,live] at run
      subst t
      exact ⟨i,fun _ ne => Finmap.lookup_erase_ne ne⟩

private theorem footprint {M : PointerMachine} {s t : M.State} {w p : ℕ}
    (run : Trace M s t w p) :
    ∃ keys : Finset ℕ, keys.card ≤ w ∧ ∀ i ∉ keys, t.heap.lookup i = s.heap.lookup i := by
  induction run with
  | refl => exact ⟨∅,le_rfl,fun _ _ => rfl⟩
  | weaken _ time _ ih =>
    obtain ⟨ks,bound,eq⟩ := ih
    exact ⟨ks,bound.trans time,eq⟩
  | step st _ ih =>
    obtain ⟨j,eq⟩ := one_row st
    obtain ⟨ks,bound,old⟩ := ih
    refine ⟨insert j ks,(Finset.card_insert_le ..).trans (Nat.succ_le_succ bound),?_⟩
    intro i m
    rw [Finset.mem_insert,not_or] at m
    exact (old i m.2).trans (eq i m.1)

/-- Allocation and release count as changes, including when a later
allocation reuses an address. No bound on the number of registers is needed. -/
theorem changed_rows_le {R : ℕ} {P : Routine R 10} {s t : Store R 10} {w peak : ℕ}
    (run : P.Runs s t w peak) (keys : Finset ℕ)
    (diff : ∀ i ∈ keys, t.heap.lookup i ≠ s.heap.lookup i) : keys.card ≤ w := by
  obtain ⟨_,_,trace⟩ := run
  obtain ⟨ks,bound,same⟩ := footprint trace
  exact (Finset.card_le_card (show keys ⊆ ks from fun i m =>
    Classical.byContradiction fun h => diff i m (same i h))).trans bound

end DCH.Unified.Merger.DisjointCoreFront
