module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Reclaimed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open DCH.Unified.JoinDelete
open FingerTree.Code.Flow

/-- A release is the only instruction that decreases the number of live
rows, and it removes exactly one. -/
private theorem step_loss {M : PointerMachine} {s t : M.State} (ok : M.step s = some t) :
    s.heap.keys.card ≤ t.heap.keys.card + 1 := by
  cases op : M.code s.pc with
  | halt => simp [step,op] at ok
  | less x y _ _ | arithmetic _ x y _ _ =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [step,op,hx,hy] at ok
    subst t
    exact Nat.le_succ _
  | read p i r _ | write p i r _ =>
    cases hp : s.reg p with
    | nil | scalar => simp [step,op,hp] at ok
    | ptr a =>
      cases lk : s.heap.lookup a with
      | none => simp [step,op,hp,lk] at ok
      | some row =>
        simp [step,op,hp,lk] at ok
        subst t
        first
        | exact Nat.le_succ _
        | simp only [keys_insert_eq,Finset.insert_eq_of_mem
            (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk))]
          exact Nat.le_succ _
  | release p _ =>
    cases hp : s.reg p with
    | nil | scalar => simp [step,op,hp] at ok
    | ptr a =>
      by_cases live : a ∈ s.heap
      · simp [step,op,hp,live] at ok
        subst t
        exact (keys_erase_card_of_mem (Finmap.mem_keys.mpr live)).symm.le
      simp [step,op,hp,live] at ok
  | alloc =>
    simp [step,op] at ok
    subst t
    simp only [keys_insert_eq]
    exact (Finset.card_le_card (Finset.subset_insert ..)).trans (Nat.le_succ _)
  | equal | clear | constant | copy =>
    simp [step,op] at ok
    subst t
    exact Nat.le_succ _

theorem release_lower_bound {P : Machine} {s t : State} {work peak : ℕ}
    (run : P.Runs s t work peak) : s.size ≤ t.size + work := by
  have cost {M : PointerMachine} {x y : M.State} {w p} (path : Trace M x y w p) :
      x.heap.keys.card ≤ y.heap.keys.card + w := by
    induction path with
    | refl => exact le_rfl
    | step h _ ih => have := step_loss h;omega
    | weaken _ _ _ ih => omega
  obtain ⟨_,_,go⟩ := run
  exact cost go

theorem same_result {P : Machine} {s t u : State} {i j p q : ℕ}
    (a : P.Runs s t i p) (b : P.Runs s u j q) : t = u := by
  obtain ⟨_,ht,x,_⟩ := a.call
  obtain ⟨_,hu,y,_⟩ := b.call
  exact ht.symm.trans ((congrArg P.memory (x.unique y).1).trans hu)

end DCH.Unified.Merger.DisjointCoreTwoPhase
