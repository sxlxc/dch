module

public import DCH.Parametric.OuterCalls

/-! The asymmetric forced-move estimate on an entire outer epoch.
The schedule is generated from primary operations, including interspersed
changes of physical spans. Coordinate values may be reinserted. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer

open Kinetic JoinDelete BlockState Tournament IntervalTree.Ledger Finset
open scoped Classical

def endPop (w : Population) : List Mutation → Population
  | [] => w
  | c::cs => endPop (w.after c) cs

theorem history_append (w : Population) (xs ys : List Mutation) :
    w.history (xs++ys) = w.history xs ++ (endPop w xs).history ys := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => simp [Population.history,endPop,ih,List.append_assoc]

theorem life_append (h : ℕ) (r : Point → ℕ) (xs ys : List (ℕ × Update)) :
    LifeScheduled h r (xs++ys) ↔ LifeScheduled h r xs ∧ LifeScheduled h (LastRanks r xs) ys := by
  induction xs generalizing r with
  | nil => simp [LifeScheduled,LastRanks]
  | cons x xs ih => rcases x with ⟨k,u⟩; simp [LifeScheduled,LastRanks,ih,and_assoc]

theorem count_concat (s : ℕ) (xs ys : List (ℕ × Update)) :
    deletions (compile s (xs++ys)) = deletions (compile s xs) + deletions (compile s ys) := by
  simp [compile,deletions]

theorem laced_deletions {σ rep} {bs : List (Birth (σ := σ) rep)} {cs} (lace : Laced bs cs) (w : Population) (s : ℕ) :
    deletions (compile s (w.history cs)) = 0 := by
  induction lace generalizing w with
  | nil => rfl
  | place _ _ _ ih => exact ih _
  | join b _ ih =>
    simp only [Population.history,Birth.change,Population.updates,count_concat,ih,Nat.add_zero]
    by_cases bar : b.rank%s=0 <;> simp [compile,Update.events,deletions,bar]

theorem call_deletions {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    {s v : Epoch hs A j} {cs inp d t} (run : Call hs A j s cs inp d t v) (w : Population) (stride : ℕ) :
    deletions (compile stride (w.history cs)) = d := by
  cases run with
  | insert _ _ _ _ _ _ _ _ lace => exact laced_deletions lace _ _
  | erase s c i cell live hit fresh run geo ranks incl =>
    let ps := resurfacingMoves (s.head.blocks.get c.slot).lines w.retained c.line w.span
    have none (as : List Point) : deletions (compile stride (as.map (fun p => (0,Update.force p)))) = 0 := by
      induction as with
      | nil => rfl
      | cons a as ih => simpa [deletions,Update.events] using ih
    have split : w.history [.erase (s.head.blocks.get c.slot).lines c.line] =
        [(0,Update.remove c.line)]++ps.map (fun a => (0,Update.force a)) := by simp [Population.history,Population.updates,ps]
    rw [split,count_concat,none]; rfl
  | place => rfl

inductive Run {σ ops rep φ C H D} (hs : Merger.Spec (σ := σ) ops rep φ C) (A : Instance H D) (j : ℕ) :
    Epoch hs A j → List Mutation → List Point → ℕ → ℕ → Epoch hs A j → Prop
  | nil (s : Epoch hs A j) : Run hs A j s [] [] 0 0 s
  | cons {s u v cs tail ps more e d t cost} (first : Call hs A j s cs ps e t u)
      (next : Run hs A j u tail more d cost v) :
      Run hs A j s (cs++tail) (ps++more) (e+d) (t+cost) v

theorem run_schedule {σ ops rep φ C H D j} {hs : Merger.Spec (σ := σ) ops rep φ C} {A : Instance H D}
    {s v : Epoch hs A j} {cs ps d t} (run : Run hs A j s cs ps d t v) (w : Population)
    (r : Point → ℕ) (cal : Calibrated hs s.head r) (large : 256 ≤ j) (stride : ℕ) :
    LifeScheduled (rankBudget j) r (w.history cs) ∧
    (∀ k old B H, (k,Update.promote old B H) ∈ w.history cs → B ⊆ s.lines ∪ ps.toFinset) ∧
    deletions (compile stride (w.history cs)) = d ∧ v.lines.card+d = s.lines.card+ps.length := by
  induction run generalizing r w with
  | nil s => exact ⟨trivial,by simp [Population.history],rfl,by simp⟩
  | @cons s u v cs tail ps more e d t cost first next ih =>
    obtain ⟨scheduled,cal',scope,includes,firstLen⟩ := call_effect first w r cal large
    obtain ⟨later,moreScope,count,size⟩ := ih (endPop w cs) (LastRanks r (w.history cs)) cal'
    rw [history_append,life_append,count_concat,call_deletions first,count,List.toFinset_append,List.length_append]
    refine ⟨⟨scheduled,later⟩,?_,rfl,by omega⟩
    intro k old B H mem
    rw [←union_assoc]
    rcases List.mem_append.mp mem with before|after
    · exact (scope k old B H before).trans subset_union_left
    · exact (moreScope k old B H after).trans (Finset.union_subset_union includes (subset_refl _))

/-- Forced physical moves in the checked witness model over a mixed
epoch. The only secondary-side hypothesis is liveness/placement legality.
There is no initial-rank, schedule, uniqueness-of-coordinate, or
per-promotion population hypothesis. -/
theorem forced_of_calls {σ ops rep φ C H D j} (hs : Merger.Spec (σ := σ) ops rep φ C) (A : Instance H D)
    {v : Epoch hs A j} {cs ps d t} (run : Run hs A j (Epoch.start hs A j) cs ps d t v) (w : Population)
    (empty : w.blocks = ∅) (legal : w.Legal cs) (large : 256 ≤ j) (b : ℕ) :
    let h := rankBudget j
    let stride := h/(b+1)+1
    let events := compile stride (w.history cs)
    (events.map Event.cost).sum ≤ 2*ps.length*b + 2*stride*d := by
  let h := rankBudget j
  let stride := h/(b+1)+1
  have cal : Calibrated hs (Epoch.start hs A j).head (fun _ => 0) := ⟨trivial,fun _ _ => rfl⟩
  obtain ⟨sched,scope,count,size⟩ := run_schedule run w (fun _ => 0) cal large stride
  have allowed := history_checked w ⟨∅,∅⟩ stride cs legal (fun B m => (notMem_empty B (empty ▸ m)).elim)
  change ∀ k old B H, _ → B ⊆ ∅ ∪ ps.toFinset at scope
  simp only [empty_union] at scope
  have bank := lifetime_forced h b ps.toFinset (w.history cs) sched scope allowed
  change (v.lines.card+d = (∅ : Finset Point).card+ps.length) at size
  simp only [card_empty,zero_add] at size
  change _ ≤ (ps.toFinset.card + deletions (compile stride (w.history cs)))*b + 2*stride*deletions (compile stride (w.history cs)) at bank
  rw [count] at bank
  exact bank.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by have := ps.toFinset_card_le; omega)) _)

end DCH.Parametric.Outer
