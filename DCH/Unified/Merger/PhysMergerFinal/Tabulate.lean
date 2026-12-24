module
public import DCH.Machine.RegisterBank
public import DCH.Unified.JoinDelete.Ops
import Mathlib.Tactic

/-! Execute a fixed table of routines on the same working registers.
Each result is copied to a separate register that all later calls preserve. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine DCH.Unified.JoinDelete

variable {m n : ℕ}

def tabulateList (code : Fin n → Routine m 10) (src : Fin m) :
    List (Fin n) → Routine (m+n) 10
  | [] => .skip _ _
  | i :: is => .seq (Fin.castAdd n src) (tabulateList code src is)
      (.seq (Fin.castAdd n src) ((code i).bank n)
        (rCopy (Fin.castAdd n src) (Fin.natAdd m i)))

/-- The index set determines the instruction text at compile time. -/
def tabulate (code : Fin n → Routine m 10) (src : Fin m) : Routine (m+n) 10 :=
  tabulateList code src (List.finRange n)

/-- The supplied invariant covers the entire working store. It may allow
the scratch registers of an individual call to change. Each result takes
one copy instruction and two control transfers in addition to the call. -/
theorem tabulate_runs {s : Store m 10} {code : Fin n → Routine m 10} {src : Fin m}
    {p : Fin n → Word → Prop} {k : ℕ} {inv : Store m 10 → Prop}
    (start : inv s)
    (run : ∀ v, inv v → ∀ i, ∃ t, (code i).Runs v t k s.size ∧ inv t ∧ p i (t.reg src))
    (scratch : Fin n → Word) :
    ∃ t, (tabulate code src).Runs (s.extend scratch) t (n*(k+3)) s.size ∧ inv t.base ∧
      ∀ i, p i (t.extra i) := by
  have go (is : List (Fin n)) :
      ∃ t, (tabulateList code src is).Runs (s.extend scratch) t (is.length*(k+3)) s.size ∧
        inv t.base ∧ ∀ i ∈ is, p i (t.extra i) := by
    induction is with
    | nil =>
      rw [List.length_nil,Nat.zero_mul]
      exact ⟨s.extend scratch,Routine.skip_runs (s.extend scratch),
        by rwa [Store.base_extend],fun _ m => by contradiction⟩
    | cons i is ih =>
      obtain ⟨u,prev,ok,old⟩ := ih
      obtain ⟨v,step,next,out⟩ := run u.base ok i
      have call := (code i).bank_runs u.extra step
      rw [Store.extend_base] at call
      let a := Fin.castAdd n src
      let b := Fin.natAdd m i
      let t := (v.extend u.extra).put b ((v.extend u.extra).reg a)
      have save := rCopy_runs (v.extend u.extra) a b
      have last := Routine.seq_runs a call save
      have preserves : t.base = v := by
        have eq : t.base = (v.extend u.extra).base := by
          unfold Store.base
          congr 1
          funext j
          have ne : Fin.castAdd n j ≠ b := by
            intro e
            have := congrArg Fin.val e
            simp [b] at this
            omega
          exact Function.update_of_ne ne ..
        exact eq.trans (Store.base_extend ..)
      refine ⟨t,(Routine.seq_runs a prev last).mono ?_
        (max_le le_rfl (max_le le_rfl call.output_size)),by rwa [preserves],?_⟩
      · rw [List.length_cons,Nat.succ_mul];omega
      intro j hj
      by_cases eq : j = i
      · subst j
        simpa [t,a,b,Store.extra,Store.put,Store.extend] using out
      have ne : Fin.natAdd m j ≠ b := by
        intro e
        apply eq
        apply Fin.ext
        simpa [b] using congrArg Fin.val e
      have same : t.extra j = u.extra j := by
        change Function.update (v.extend u.extra).reg b _ (Fin.natAdd m j) = _
        rw [Function.update_of_ne ne]
        simp [Store.extend]
      rw [same]
      exact old j ((List.mem_cons.mp hj).resolve_left eq)
  obtain ⟨t,exec,ok,all⟩ := go (List.finRange n)
  rw [List.length_finRange] at exec
  exact ⟨t,exec,ok,fun i => all i (List.mem_finRange i)⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
