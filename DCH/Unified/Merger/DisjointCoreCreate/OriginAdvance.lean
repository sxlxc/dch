module
public import DCH.Unified.Merger.DisjointCoreCreate.OriginWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open MergerBands MergerInit SymbolicCreate
open MergerInit.Selection (Ready Bounds Candidates Owned commit ignoreRow judge judge_runs
  Judged peek finish_runs skip_runs pending entryRow bandRow col_mono append_entry grow)
open MergerBands.Gaps
namespace Origins

def add := lift (record.toRoutine 8)

def decideStep := branch 13 14 (branch 15 14 (branch 9 14 add (ignoreRow true)) commit)
  (ignoreRow false)

def advance := branch 0 8 commit (seq judge decideStep)

def result (gs : List SymGap) (ms : List Marker) (prev : Option SymX)
    (bs : List Band) (xs : List Exit) :=
  bs ++ pending xs (groups gs (greedy prev ms))

variable {B : Retain.Book} {s : Mem} {f : Heap} {gs : List SymGap} {ms : List Marker} {p : Option SymX}
    {bs : List Band} {xs : List Exit} {g : SymGap} {m : Marker}

def Next (B : Retain.Book) (f : Heap) (n : ℕ) (out : List Band) (t : Mem) :=
  ∃ gs ms p bs xs, Retain.Ready B f t gs ms p bs xs ∧
    gs.length+ms.length = n ∧ result gs ms p bs xs = out

theorem action_runs (a : Retain.Ready B f s (g::gs) (m::ms) p bs xs) (j : Judged s p m g) :
    ∃ t, Run decideStep s t 28 (s.size+1) ∧
      Next B f ((g::gs).length+ms.length) (result (g::gs) (m::ms) p bs xs) t := by
  let code := if accept p m then
      (if symLtX m.origin g.hi then (if symLtX g.lo m.origin then add else ignoreRow true)
       else commit) else ignoreRow false
  have step : ∃ t, Run code s t 25 (s.size+1) ∧
      Next B f ((g::gs).length+ms.length) (result (g::gs) (m::ms) p bs xs) t := by
    unfold code
    split
    · rename_i take
      split
      · rename_i below
        split
        · rename_i above
          obtain ⟨t,run,b,_⟩ := record_runs a take
          refine ⟨t,run,_,_,_,_,_,b,rfl,?_⟩
          simp [result,greedy,take,groups,takeBand,DCH.MarkerGap.readWhile,below,keepBand,above,pending]
        rename_i above
        obtain ⟨t,run,b⟩ := Retain.skip_runs a true take
        refine ⟨t,run.mono (by decide) (by omega),_,_,_,_,_,b,rfl,?_⟩
        simp [result,greedy,take,groups,takeBand,DCH.MarkerGap.readWhile,below,keepBand,above,pending]
      rename_i below
      obtain ⟨t,run,b⟩ := Retain.finish_runs a
      refine ⟨t,run.mono (by decide) le_rfl,_,_,_,_,_,b,by simp;omega,?_⟩
      have empty (ds : List Band) : pending [] ds = ds := by cases ds <;> simp [pending]
      unfold result
      rw [empty]
      simp [greedy,take,groups,takeBand,DCH.MarkerGap.readWhile,below,keepBand,pending]
    rename_i reject
    obtain ⟨t,run,b⟩ := Retain.skip_runs a false (by simpa using reject)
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

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
