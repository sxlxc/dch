module

public import DCH.Unified.Merger.MergerInit.Advance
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
open DCH.Perturb.Sparse.Physical (encode)

open Machine Gaps

def rate := 3*symCmpXClock+64
def sweep := loop 1 8 advance

variable {s : Mem} {f : Rows 10} {gs : List SymGap} {ms : List Marker} {p : Option SymX}
    {bs : List Band} {xs : List Exit} {g : SymGap}

theorem advance_runs (a : Ready f s (g::gs) ms p bs xs) :
    ∃ t, Run advance s t rate (s.size+1) ∧
      Next f (gs.length+ms.length) (result (g::gs) ms p bs xs) t := by
  cases ms with
  | nil =>
    have zero : s.reg 0 = .nil := by
      have c := a.stream;generalize s.reg 0 = w at *;cases c;rfl
    obtain ⟨t,run,b⟩ := finish_runs a
    refine ⟨t,(cond (b:=true) (p:=commit) (q:=seq judge decideStep) (i:=0) (j:=8)
      (by simp [zero,a.nil]) run).mono (by unfold rate;omega) (by omega),
      _,_,_,_,_,b,rfl,?_⟩
    have empty (ds : List Band) : pending [] ds = ds := by cases ds <;> simp [pending]
    unfold result
    rw [empty]
    simp [place,greedy,pending,takeBand,DCH.MarkerGap.readWhile,keepBand]
  | cons m ms =>
    obtain ⟨_,_,ptr,_⟩ := peek a.stream
    obtain ⟨u,go,b,j⟩ := judge_runs a
    obtain ⟨t,run,out⟩ := action_runs b j
    have sz := go.size
    refine ⟨t,(cond (b:=false) (p:=commit) (q:=seq judge decideStep) (i:=0) (j:=8)
      (by simp [ptr,a.nil]) (go.then run)).mono (by unfold rate;omega) (by omega),?_⟩
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using out

theorem sweep_runs (a : Ready f s gs ms p bs xs) :
    let n := gs.length+ms.length
    ∃ t, Run sweep s t ((rate+2)*n+1) (s.size+n) ∧
      Owned f t.heap (t.reg 10) (t.reg 12) ∧
      Records t.heap (t.reg 10) (result gs ms p bs xs) := by
  generalize e : gs.length+ms.length = n
  induction n using Nat.strong_induction_on generalizing s gs ms p bs xs with
  | h n ih =>
    cases gs with
    | nil =>
      have zero : s.reg 1 = .nil := by
        have c := a.bounds;generalize s.reg 1 = w at *;cases c;rfl
      exact ⟨s,(done (p:=advance) (zero.trans a.nil.symm)).mono (by omega) (by omega),
        a.mem,by simpa [result,place,pending] using a.rows⟩
    | cons g gs =>
      have nonzero : s.reg 1 ≠ s.reg 8 := by
        rw [a.nil];have c := a.bounds;generalize s.reg 1 = w at *;cases c; simp
      obtain ⟨u,go,ys,zs,q,cs,ds,b,len,eq⟩ := advance_runs a
      rw [List.length_cons] at e
      obtain ⟨t,run,owned,out⟩ := ih (gs.length+ms.length) (by omega) b len
      have size := go.size
      rw [eq] at out
      refine ⟨_,(more nonzero go run).mono ?_ ?_,owned,out⟩
      · rw [show n = gs.length+ms.length+1 by omega,Nat.mul_add _ _ 1,Nat.mul_one]
        omega
      omega

def setup : Step 16 10 := .seqList [.clear 2,.clear 8,.clear 10,.clear 11,.clear 12,.const (-1) 14]
def routine := seq (lift (setup.toRoutine 8)) sweep

theorem routine_runs (bounds : Bounds s.heap (s.reg 1) gs) (rows : Candidates s.heap (s.reg 0) ms) :
    let n := gs.length+ms.length
    ∃ t, Run routine s t ((rate+2)*n+13) (s.size+n) ∧
      Owned s.heap t.heap (t.reg 10) (t.reg 12) ∧
      Records t.heap (t.reg 10) (place gs (greedy none ms)) := by
  let u := (((((s.put 2 .nil).put 8 .nil).put 10 .nil).put 11 .nil).put 12 .nil).put 14 (value .lt)
  have first : Run (lift (setup.toRoutine 8)) s u 11 s.size :=
    bank (Step.sound _ _ (by simp +decide [setup,Step.seqList,Step.exec,u,Store.put,value,encode])).1
  have a : Ready s.heap u gs ms none [] [] := by
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
    · simpa +decide [u,Store.put] using Owned.empty s.heap
    · rw [show u.reg 10 = .nil by simp +decide [u,Store.put]];exact .nil
    · rw [show u.reg 11 = .nil by simp +decide [u,Store.put]];exact .nil _
    · simp +decide [u,Store.put]
    · simp [u,Store.put]
    · simpa +decide [u,Store.put] using bounds
    · simpa +decide [u,Store.put] using rows
    simp +decide [Previous,u,Store.put]
  obtain ⟨t,run,mem,out⟩ := sweep_runs a
  have size : u.size = s.size := rfl
  have empty (ds : List Band) : pending [] ds = ds := by cases ds <;> simp [pending]
  exact ⟨_,(first.then run).mono (by omega) (by omega),mem,by simpa [result,empty] using out⟩

end Selection
end DCH.Unified.Merger.MergerInit
