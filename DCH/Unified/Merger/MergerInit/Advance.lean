module

public import DCH.Unified.Merger.MergerInit.Judge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Selection

open Machine Gaps

def commit := lift (finish.toRoutine 8)
def add := lift (insert.toRoutine 8)
def ignoreRow (b : Bool) := lift ((skip b).toRoutine 8)

def decideStep := branch 13 14 (branch 15 14 (branch 9 14 add (ignoreRow true)) commit)
  (ignoreRow false)

def advance := branch 0 8 commit (seq judge decideStep)

def pending (xs : List Exit) : List Band → List Band
  | [] => []
  | b::bs => ⟨b.lo,b.hi,xs ++ b.exits⟩::bs

def result (gs : List SymGap) (ms : List Marker) (prev : Option SymX)
    (bs : List Band) (xs : List Exit) :=
  bs ++ pending xs (place gs (greedy prev ms))

variable {s : Mem} {f : Rows 10} {gs : List SymGap} {ms : List Marker} {p : Option SymX}
    {bs : List Band} {xs : List Exit} {g : SymGap} {m : Marker}

theorem skip_runs (a : Ready f s gs (m::ms) p bs xs) (b : Bool) :
    ∃ t, Run (ignoreRow b) s t 3 s.size ∧
      Ready f t gs ms (if b then some m.right else p) bs xs := by
  obtain ⟨i,r,head,rd,_,_,hi,tail⟩ := peek a.stream
  let t := if b then (s.put 2 (r 1)).put 0 (r 2) else s.put 0 (r 2)
  have ev : (skip b).exec s = some t := by
    cases b <;> simp +decide [skip,Step.exec,head,a.mem.inc _ _ rd,t,Store.put]
  have keep : Built f t bs xs := by
    apply a.toBuilt.keep
    · cases b <;> rfl
    intro k hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl <;> cases b <;> simp +decide [t,Store.put]
  refine ⟨t,?_,keep,?_,?_,?_⟩
  · cases b
    · exact (bank (Step.sound _ _ ev).1).mono (by decide) le_rfl
    exact bank (Step.sound _ _ ev).1
  · cases b <;> simpa +decide [t,Store.put] using a.bounds
  · cases b <;> simpa +decide [t,Store.put] using tail
  cases b
  · simpa +decide [t,Store.put] using a.last
  simpa +decide [t,Store.put,Previous] using hi

def Next (f : Rows 10) (n : ℕ) (out : List Band) (t : Mem) :=
  ∃ gs ms p bs xs, Ready f t gs ms p bs xs ∧
    gs.length+ms.length = n ∧ result gs ms p bs xs = out

theorem action_runs (a : Ready f s (g::gs) (m::ms) p bs xs) (j : Judged s p m g) :
    ∃ t, Run decideStep s t 28 (s.size+1) ∧
      Next f ((g::gs).length+ms.length) (result (g::gs) (m::ms) p bs xs) t := by
  let code := if accept p m then
      (if symLtX m.origin g.hi then (if symLtX g.lo m.origin then add else ignoreRow true)
       else commit) else ignoreRow false
  have step : ∃ t, Run code s t 25 (s.size+1) ∧
      Next f ((g::gs).length+ms.length) (result (g::gs) (m::ms) p bs xs) t := by
    unfold code
    split
    · rename_i take
      split
      · rename_i below
        split
        · rename_i above
          obtain ⟨t,run,b⟩ := insert_runs a
          refine ⟨t,run,_,_,_,_,_,b,rfl,?_⟩
          simp [result,greedy,take,place,takeBand,DCH.MarkerGap.readWhile,below,keepBand,above,pending]
        rename_i above
        obtain ⟨t,run,b⟩ := skip_runs a true
        refine ⟨t,run.mono (by decide) (by omega),_,_,_,_,_,b,rfl,?_⟩
        simp [result,greedy,take,place,takeBand,DCH.MarkerGap.readWhile,below,keepBand,above,pending]
      rename_i below
      obtain ⟨t,run,b⟩ := finish_runs a
      refine ⟨t,run.mono (by decide) le_rfl,_,_,_,_,_,b,by simp;omega,?_⟩
      have empty (ds : List Band) : pending [] ds = ds := by cases ds <;> simp [pending]
      unfold result
      rw [empty]
      simp [greedy,take,place,takeBand,DCH.MarkerGap.readWhile,below,keepBand,pending]
    rename_i reject
    obtain ⟨t,run,b⟩ := skip_runs a false
    refine ⟨t,run.mono (by decide) (by omega),_,_,_,_,_,b,rfl,?_⟩
    simp [result,greedy,reject]
  obtain ⟨t,run,out⟩ := step
  refine ⟨t,?_,out⟩
  have first : Run (if accept p m then branch 15 14 (branch 9 14 add (ignoreRow true)) commit
      else ignoreRow false) s t 27 (s.size+1) := by
    unfold code at run
    split
    · rename_i sel
      rw [ite_eq_left sel] at run
      apply Run.mono (cond (p:=branch 9 14 add (ignoreRow true)) (q:=commit) j.below ?_)
        (by decide : 26+1 ≤ 27) (max_le (Nat.le_succ _) le_rfl)
      split
      · rename_i below
        rw [ite_eq_left below] at run
        exact (cond j.above run).mono le_rfl (max_le (Nat.le_succ _) le_rfl)
      rename_i below
      rw [ite_eq_right below] at run
      exact run.mono (by decide) le_rfl
    rename_i sel
    rw [ite_eq_right sel] at run
    exact run.mono (by decide) le_rfl
  exact (cond j.selected first).mono le_rfl (max_le (Nat.le_succ _) le_rfl)

end Selection
end DCH.Unified.Merger.MergerInit
