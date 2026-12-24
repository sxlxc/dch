module

public import DCH.Parametric.RankEffects

/-! Arbitrary physical re-placement and purging may intervene between
two consecutive block promotions. These changes affect the set of hidden
residents in a witness event but preserve precisely its rank effect. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer
open Kinetic JoinDelete IntervalTree.Ledger Finset
open scoped Classical

def stripHidden : Update → Update
  | .promote old B _ => .promote old B ∅
  | u => u

def skeleton (xs : List (ℕ × Update)) := xs.map (fun z => (z.1,stripHidden z.2))

theorem same_schedule (xs ys : List (ℕ × Update)) (r : Point → ℕ) (h : ℕ) (eq : skeleton xs = skeleton ys) :
    (LifeScheduled h r xs ↔ LifeScheduled h r ys) ∧ LastRanks r xs = LastRanks r ys := by
  induction xs generalizing ys r with
  | nil => cases ys <;> simp_all [skeleton]
  | cons ku xs ih =>
    cases ys with
    | nil => simp [skeleton] at eq
    | cons kv ys =>
      obtain ⟨k,u⟩ := ku; obtain ⟨l,v⟩ := kv
      obtain ⟨same,tail⟩ := List.cons.inj eq
      obtain ⟨rfl,uv⟩ := Prod.mk.inj same
      have ranks : u.lifeRanks r = v.lifeRanks r := by cases u <;> cases v <;> simp_all [stripHidden,Update.lifeRanks]; rfl
      have valid : u.valid r h k ↔ v.valid r h k := by cases u <;> cases v <;> simp_all [stripHidden,Update.valid]
      have rest := ih ys (v.lifeRanks r) tail
      simp only [LifeScheduled,LastRanks,ranks]
      exact ⟨and_congr valid rest.1,rest.2⟩

theorem same_inside (xs ys : List (ℕ × Update)) (U : Finset Point) (eq : skeleton xs = skeleton ys)
    (inside : ∀ k old B H, (k,Update.promote old B H) ∈ xs → B ⊆ U) :
    ∀ k old B H, (k,Update.promote old B H) ∈ ys → B ⊆ U := by
  intro k old B H mem
  have haveIt : (k,Update.promote old B ∅) ∈ skeleton xs := eq ▸ List.mem_map_of_mem mem
  obtain ⟨⟨i,u⟩,occ,yes⟩ := List.mem_map.mp haveIt
  cases u with
  | promote os bs hs =>
    obtain ⟨rfl,more⟩ := Prod.mk.inj yes
    obtain ⟨rfl,rfl,_⟩ := Update.promote.inj more
    exact inside _ _ _ _ occ
  | remove | force => simp [stripHidden] at yes

inductive Laced {σ rep} : List (Birth (σ := σ) rep) → List IntervalTree.Ledger.Change → Prop
  | nil : Laced [] []
  | place {bs cs} (held : Finset Point) (span : Point → Set ℝ) (tail : Laced bs cs) :
      Laced bs (.place held span::cs)
  | join {bs cs} (b : Birth rep) (tail : Laced bs cs) : Laced (b::bs) (b.change::cs)

theorem laced_skeleton {σ rep} {bs : List (Birth (σ := σ) rep)} {cs} (lace : Laced bs cs)
    (w : Population) (held : Finset Point) :
    skeleton (w.history cs) = skeleton (bs.map (Birth.update held)) := by
  induction lace generalizing w with
  | nil => rfl
  | place _ _ _ ih => exact ih _
  | join b _ ih => exact congrArg (List.cons _) (ih _)

theorem insertion_laced {σ ops rep φ C H D j t} (hs : Merger.Spec (σ := σ) ops rep φ C) {A : Instance H D}
    (s : EpochState (Block rep) H A j t) (a : Point) (n : ℕ) (ok : s.OK (BlockState.primary hs) n)
    (fresh : a ∉ s.layer.live (BlockState.primary hs)) (large : 256 ≤ j) (cap : n ≤ 2^(j+1))
    (w : Population) (r : Point → ℕ) (cal : Calibrated hs (Head.project s) r)
    (z : Insertion rep (epochHeight j)) (run : ((Head.project s).insert hs (degree j) a).ret = some z)
    (cs : List IntervalTree.Ledger.Change) (placed : Laced z.births cs) :
    let xs := w.history (.singleton a::cs)
    LifeScheduled (rankBudget j) r xs ∧ Calibrated hs z.head (LastRanks r xs) ∧
      ∀ k old B H, (k,Update.promote old B H) ∈ xs → B ⊆ insert a (s.layer.live (BlockState.primary hs)) := by
  let reference := w.history (.singleton a::z.births.map Birth.change)
  let real_ := w.history (.singleton a::cs)
  have eq : skeleton real_ = skeleton reference := by
    simp only [real_,reference,Population.history,Population.updates,List.nil_append,births_history]
    exact laced_skeleton placed _ _
  obtain ⟨sched,last⟩ := same_schedule real_ reference r (rankBudget j) eq
  obtain ⟨legal,bound,scope⟩ := insert_effect hs s a n ok fresh large cap w r cal z run
  exact ⟨sched.mpr legal,last ▸ bound,same_inside reference real_ _ eq.symm scope⟩

end DCH.Parametric.Outer
