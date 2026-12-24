module

public import DCH.Splitter.ProbeSchedule
import Mathlib.Tactic

/-! A bisection tree built from successive pairs of the linked candidate stream realizes the midpoint layout. Every record consumed in a subtree comes from the preceding subtree’s returned tail. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


/-- The function names successive tails for reasoning. The builder
receives one list and uses its head and tail only. -/
def Feeds (row : ℕ → α) (src : ℕ → List (α × α)) (N : ℕ) :=
  ∀i,i<N → src i=neighbors row i :: src (i+1)

variable {row : ℕ → α} {src : ℕ → List (α × α)} {N : ℕ}

theorem Schedule.nil_iff {flags : List Bool} {n t : ℕ} (run : Schedule n flags t) :
    flags=[] ↔ n=0 := by
  cases run with
  | done => simp
  | step pos => simp [pos.ne']

theorem Feeds.fill (ready : Feeds row src N) {flags : List Bool} {n t : ℕ}
    (plan : Schedule n flags t) (short : Bool) (lo stop : ℕ)
    (ord : lo≤stop) (hi : stop≤N) (size : stop-lo=n-short.toNat) :
    ∃time,Fill flags short (src lo) (layout row lo stop 0) (src stop) time ∧ time≤18*(stop-lo)+2 := by
  induction plan generalizing lo stop short with
  | done =>
    have eq : stop=lo := by omega
    subst stop
    rw [layout,ite_eq_right (by omega)]
    exact ⟨_,.empty,by omega⟩
  | @step n k a m odd flags pos head tail ih =>
    have width := head.size
    by_cases same : stop=lo
    · subst stop
      rw [layout,ite_eq_right (by omega)]
      have small : k=0 := by cases odd <;> cases short <;> simp_all only [Bool.toNat_true,Bool.toNat_false] <;> omega
      have last : flags=[] := tail.nil_iff.mpr small
      subst flags
      have two : odd=true ∧ short=true := by cases odd <;> cases short <;> simp_all
      rw [two.1,two.2]
      exact ⟨_,.zero,by omega⟩
    · have lt : lo<stop := by omega
      let j := lo+(stop-1-lo)/2
      have one : lo≤j := Nat.le_add_right ..
      have two : j<stop := by unfold j;omega
      have live : odd=false ∨ short=false ∨ flags≠[] := by
        cases odd with
        | false => exact .inl rfl
        | true =>
          cases short with
          | false => exact .inr (.inl rfl)
          | true =>
            refine .inr (.inr fun eq => ?_)
            have := tail.nil_iff.mp eq
            simp only [Bool.toNat_true] at width size
            omega
      have parts : j-lo=k-(short || !odd).toNat ∧ stop-(j+1)=k-(short && !odd).toNat := by
        unfold j
        cases odd <;> cases short <;> simp_all only [Bool.toNat_true,Bool.toNat_false,
          Bool.not_false,Bool.not_true,Bool.false_and,Bool.true_and,Bool.false_or,Bool.true_or] <;> omega
      obtain ⟨i,front,fee⟩ := ih _ lo j one (two.le.trans hi) parts.1
      obtain ⟨u,back,paid⟩ := ih _ (j+1) stop two hi parts.2
      rw [ready j (two.trans_le hi)] at front
      rw [layout,ite_eq_left lt,ite_eq_left rfl]
      exact ⟨_,.branch live front back,by omega⟩

inductive Narrow (count : ℕ) (input : List (α × α)) : Node α → List (α × α) → ℕ → Prop
  | build {flags prepare node rest time}
      (make : Schedule count flags prepare) (run : Fill flags false input node rest time) :
      Narrow count input node rest (prepare+time)

theorem Feeds.narrow (ready : Feeds row src N) (lo stop : ℕ) (ord : lo≤stop) (hi : stop≤N) :
    ∃time,Narrow (stop-lo) (src lo) (layout row lo stop 0) (src stop) time ∧ time≤32*(stop-lo)+3 := by
  obtain ⟨flags,t,plan,bound⟩ := schedule (stop-lo)
  obtain ⟨u,run,fee⟩ := ready.fill plan false lo stop ord hi rfl
  exact ⟨_,.build plan run,by omega⟩

end DCH.OracleArray.ProbeTree
