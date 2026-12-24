module

public import DCH.Unified.Merger.MergerInit.Entry
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Native

open Packed Gaps
variable {s t u : S} {f : Rows 10} {xs : List Packed.Cell}

def step := seq (twoCols 2 4) (seq (pushExit.toRoutine 8) ((look 4).toRoutine 8))
def loop := repeatWhileNeq 7 8 8 step
def entries := seq ((rClear 3) : Code) (seq ((look 4).toRoutine 8) loop)

theorem loop_runs {acc : List Exit} (a : Good f s) (es : List Exit)
    (read : Reads f (s.reg 0) (es.flatMap Packed.exit ++ xs))
    (flag : Flag s 4 (es.flatMap Packed.exit ++ xs))
    (low : high 4 xs = false) (prev : Entries s.g .nil acc (s.reg 3)) :
    ∃ t, Run f loop s t (272*es.length+1) (11*es.length) ∧ Top s t ∧
      t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧
      Entries t.g .nil (acc ++ es) (t.reg 3) ∧ Reads f (t.reg 0) xs := by
  induction es generalizing s acc with
  | nil =>
    have eq := (not_ne_iff.mp (flag.not.mpr (by simpa using low))).trans a.nil
    exact ⟨s,a.stop eq,fun _ _ _ => rfl,rfl,rfl,by simpa using prev,read⟩
  | cons pair es ih =>
    obtain ⟨x,y⟩ := pair
    have ne := flag.mpr (by cases x <;> simp [high,Packed.exit,Packed.column])
    rw [List.flatMap_cons,List.append_assoc] at read
    obtain ⟨v,go,k,save,l,r,tail⟩ := twoCols_runs a 2 4 (by decide) (by decide) x y read
    obtain ⟨w,one,h,e,i,j,m⟩ := exit_runs go.ok x y l r
      (by rw [save 3 (by decide) (by decide)];exact prev.mono go.inc)
    obtain ⟨u,two,g,fixed,z,ok,_,_⟩ := look_runs one.ok 4 (by rw [e];exact tail)
    obtain ⟨t,run,p,i',j',rows,rem⟩ := ih two.ok (by rw [z,e];exact tail) ok
      (by rw [fixed 3 (by decide) (by decide)];exact m.mono two.inc)
    refine ⟨t,((go.then (one.then two)).more run ne).mono (by rw [List.length_cons];omega)
      (by rw [List.length_cons];omega),((k.trans h).trans g).trans p,?_,?_,?_,rem⟩
    · rw [i',fixed 1 (by decide) (by decide),i,save 1 (by decide) (by decide)]
    · rw [j',fixed 2 (by decide) (by decide),j,save 2 (by decide) (by decide)]
    simpa using rows

theorem entries_runs (a : Good f s) (es : List Exit)
    (read : Reads f (s.reg 0) (es.flatMap Packed.exit ++ xs)) (low : high 4 xs = false) :
    ∃ t, Run f entries s t (272*es.length+11) (11*es.length) ∧ Top s t ∧
      t.reg 1 = s.reg 1 ∧ t.reg 2 = s.reg 2 ∧
      Entries t.g .nil es (t.reg 3) ∧ Reads f (t.reg 0) xs := by
  let v := s.put 3 .nil
  have cp : Run f (rClear 3) s v 1 0 := ⟨rClear_runs _ _,a.put _ _ (by decide) (by decide),fun _ _ => id⟩
  have top : Top s v := fun i l _ => Function.update_of_ne (by intro e;subst i;revert l;decide) _ _
  have rd : Reads f (v.reg 0) (es.flatMap Packed.exit ++ xs) := by simpa +decide [v,S.put] using read
  obtain ⟨u,go,h,k,z,p,_,_⟩ := look_runs cp.ok 4 rd
  obtain ⟨t,run,g,i,j,m,c⟩ := loop_runs (acc:=[]) go.ok es (by rw [z];exact rd) p low
    (by rw [k 3 (by decide) (by decide),show v.reg 3 = .nil by simp [v,S.put]];exact .nil _)
  refine ⟨_,(cp.then (go.then run)).mono (by omega) (by omega),(top.trans h).trans g,?_,?_,m,c⟩
  · rw [i,k 1 (by decide) (by decide)];simp +decide [v,S.put]
  rw [j,k 2 (by decide) (by decide)];simp +decide [v,S.put]

end Native
end DCH.Unified.Merger.MergerInit
