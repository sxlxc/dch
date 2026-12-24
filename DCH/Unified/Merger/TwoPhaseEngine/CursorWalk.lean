module
public import DCH.Unified.Merger.TwoPhaseEngine.WalkGeneral
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreTwoPhase ColumnRay PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {s : State} {h : Heap} {w : Loc} {τ : Params}
  {T : Finset Point} {H : Finset Shortcut} {a : Point} {n : ℕ} {loc : Point → Loc}

/-- The eastward walk stops on the first strict successor of the pivot.
The proof counts its visits. The machine never loads a length. -/
def scanEast : Machine := repeatWhileNeq (port 14) (high 15) (port 27) (probe true)

def fromWest : Machine := .seq (port 27) (probe true) scanEast

theorem fromWest_runs (path : Path true T H τ h loc)
    (ready : (Exact.point w).ready h)
    (signs : ∀ z ∈ ClippedChain T H, Exact.XSign true (Exact.point w) τ (loc z))
    (dom : InnerSpan (UpperChain T) (w.eval τ).1) (sub : CertRefine.Seed.Contains h s.heap)
    (cur : At s w (loc a)) (m : a ∈ ClippedChain T H) (lt : Before true a (w.eval τ).1)
    (bound : Budget true T H a (w.eval τ).1 n) :
    ∃ t, fromWest.Runs s t (rate*n) s.size ∧ Keep s t ∧ Found true T H τ loc w t ∧
      (s.reg (port 14) ≠ s.reg (high 15) → scanEast.Runs s t (rate*n+1) s.size) := by
  induction n generalizing a s with
  | zero => exact (Nat.lt_irrefl 0 (bound.pos m lt)).elim
  | succ n ih =>
    obtain ⟨b,mb,arc⟩ := neighbor m lt dom
    obtain ⟨u,go,keep,next,prev,bit⟩ := probe_runs path sub cur ready arc mb (signs b mb)
    have tail : ∃ t, scanEast.Runs u t (rate*n+1) u.size ∧ Keep u t ∧ Found true T H τ loc w t := by
      by_cases le : (b.1 ≤ (w.eval τ).1)
      · obtain ⟨t,_,kept,out,loop⟩ := ih (by rw [keep.1];exact sub) next mb le (bound.step arc lt)
        exact ⟨t,loop (mt bit.mp le.not_gt),kept,out⟩
      have done : scanEast.Runs u u 1 u.size := whileNeq_done (bit.mpr (lt_of_not_ge le))
      exact ⟨u,done.mono (by omega) le_rfl,⟨rfl,fun _ _ _ => rfl⟩,
        found path arc lt le next prev⟩
    obtain ⟨t,run,kt,out⟩ := tail
    have fee : 11 + Zone.cost false true + 2 + rate*n = rate*(n+1) := by
      rw [Nat.mul_succ]; unfold rate; omega
    refine ⟨t,(Routine.seq_runs (port 27) go run).mono (by omega) (max_le le_rfl go.output_size),
      ⟨kt.1.trans keep.1,fun j l r => (kt.2 j l r).trans (keep.2 j l r)⟩,out,fun ne => ?_⟩
    exact (whileNeq_step ne go run).mono (by omega)
      (max_le (max_le le_rfl le_rfl) (max_le go.output_size go.output_size))

/-- The visible vertices in the cursor interval suffice as a budget. -/
theorem budget_of_cover {x : ℝ} {work : Finset Point}
    (cover : ∀ p ∈ ClippedChain T H, p.1 ∈ Set.Icc a.1 x → p ∈ work) :
    Budget true T H a x work.card := by
  intro ys ord pts
  have nd : ys.Nodup := ord.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  rw [←List.toFinset_card_of_nodup nd]
  apply Finset.card_le_card
  intro p m
  obtain ⟨mp,hp⟩ := pts p (List.mem_toFinset.mp m)
  exact cover p mp hp

end DCH.Unified.Merger.TwoPhaseEngine.Wing
