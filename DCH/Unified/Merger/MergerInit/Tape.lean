module

public import DCH.Unified.Merger.MergerInit.Windows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace BandTape

open Gaps

def carry (h : Rows 10) (w : Word) : Option Event → Prop
  | none => w = .nil
  | some e => column h w e.1

def newPair (x : Event) (hi : Option Event) : List SymGap :=
  match hi with
  | none => []
  | some y => if x.2 then [⟨x.1,y.1⟩] else []

theorem window_step (xs : List Event) (x : Event) (hi : Option Event) :
    windows ((xs ++ [x]) ++ hi.toList) = windows (xs ++ [x]) ++ newPair x hi := by
  cases hi with
  | none => simp [newPair]
  | some y => simpa [newPair] using windows_snoc xs x y

def read : Step 16 10 := .seqList [.copy 0 5,.read 0 5 6,.read 0 9 0]
def advance : Step 16 10 := .copy 5 4
def test : Step 16 10 := .ifEq 4 8 advance (.ifEq 6 14 push advance)
def loop : CertRefine.Program := repeatWhileNeq 0 8 8
  (.seq 8 (read.toRoutine 8) (test.toRoutine 8))

variable {s : Mem} {f : Rows 10} {ds : List SymGap} {x : Event} {hi : Option Event}

theorem test_runs (out : Out s f f ds) (col : column f (s.reg 5) x.1)
    (prev : carry f (s.reg 4) hi)
    (flag : s.reg 6 = Machine.value (if x.2 then .gt else .lt))
    (one : s.reg 14 = Machine.value .gt) :
    ∃ t, (test.toRoutine 8).Runs s t 13 (s.size+1) ∧
      Out t f f (newPair x hi ++ ds) ∧ t.reg 4 = s.reg 5 ∧ t.reg 0 = s.reg 0 ∧
      t.reg 14 = s.reg 14 ∧ t.reg 9 = s.reg 9 ∧ t.reg 10 = s.reg 10 := by
  have skip (ev : test.exec s = advance.exec s) (emp : newPair x hi = []) :
      ∃ t, (test.toRoutine 8).Runs s t 13 (s.size+1) ∧
        Out t f f (newPair x hi ++ ds) ∧ t.reg 4 = s.reg 5 ∧ t.reg 0 = s.reg 0 ∧
        t.reg 14 = s.reg 14 ∧ t.reg 9 = s.reg 9 ∧ t.reg 10 = s.reg 10 := by
    rw [emp,List.nil_append]
    refine ⟨s.put 4 (s.reg 5),(Step.sound _ _ ev).1,out.keep rfl ?_ ?_,?_,?_,?_,?_,?_⟩
    all_goals simp +decide [Store.put]
  cases hi with
  | none =>
    change s.reg 4 = .nil at prev
    exact skip (by simp [test,Step.exec,prev,out.nil]) rfl
  | some y =>
    obtain ⟨i,e,l⟩ := prev
    have ne : s.reg 4 ≠ s.reg 8 := by simp [e,out.nil]
    cases b : x.2 with
    | false =>
      exact skip (by simp [test,Step.exec,ne,flag,b,one,Machine.value_inj]) (by simp [newPair,b])
    | true =>
      obtain ⟨t,r,a,k,save⟩ := push_runs out col (y:=y.1) ⟨i,e,l⟩
      have eq : s.reg 6 = s.reg 14 := by simp [flag,one,b]
      have run : (test.toRoutine 8).Runs s t 13 (s.size+1) := by
        refine (Routine.branch_runs (s:=s) (b:=false) (c:=.equal 4 8)
          (by simp [Comparison.target,ne]) (Routine.branch_runs (s:=s) (b:=true) (c:=.equal 6 14)
          (by simp [Comparison.target,eq]) r)).mono le_rfl (by omega)
      refine ⟨t,run,by simpa [newPair,b] using a,k,?_,?_,?_,?_⟩
      all_goals exact save _ (by decide) (by decide) (by decide)

theorem loop_runs {w : Word} {xs : List Event} (trace : Machine.Trace f w xs)
    (out : Out s f f ds) (cur : s.reg 0 = w) (prev : carry f (s.reg 4) hi)
    (one : s.reg 14 = Machine.value .gt) :
    ∃ t, loop.Runs s t (21*xs.length+1) (s.size+xs.length) ∧
      Out t f f (windows (xs ++ hi.toList) ++ ds) ∧ t.reg 9 = s.reg 9 ∧ t.reg 10 = s.reg 10 := by
  induction trace generalizing s ds hi with
  | nil =>
    refine ⟨s,whileNeq_done (cur.trans out.nil.symm),?_,rfl,rfl⟩
    cases hi <;> exact out
  | @snoc i r x b xs lk col flag _ ih =>
    let u := ((s.put 5 (.ptr i)).put 6 (r 5)).put 0 (r 9)
    have ev : read.exec s = some u := by
      simp +decide [read,Step.seqList,Step.exec,cur,out.read _ _ lk,u,Store.put]
    have first : (read.toRoutine 8).Runs s u 5 s.size := (Step.sound _ _ ev).1
    have o : Out u f f ds := out.keep rfl (by simp +decide [u,Store.put]) (by simp +decide [u,Store.put])
    have u5 : u.reg 5 = .ptr i := by simp +decide [u,Store.put]
    obtain ⟨v,next,a,c4,c0,c14,c9,c10⟩ := test_runs (x:=(x,b)) (hi:=hi) o ⟨i,u5,col⟩
      (by simpa +decide [u,Store.put] using prev) (by simp +decide [u,Store.put,flag])
      (by simp +decide [u,Store.put,one])
    obtain ⟨t,go,res,p,q⟩ := ih (hi:=some (x,b)) a (c0.trans (by simp [u,Store.put]))
      ⟨i,c4.trans u5,col⟩ (c14.trans (by simp +decide [u,Store.put,one]))
    have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,out.nil]
    have sz : u.size = s.size := rfl
    have le := next.output_size
    rw [window_step,List.append_assoc,List.length_append,List.length_singleton]
    exact ⟨t,(whileNeq_step (g:=8) ne (Routine.seq_runs 8 first next) go).mono (by omega)
      (by omega),res,p.trans (c9.trans (by simp +decide [u,Store.put])),
      q.trans (c10.trans (by simp +decide [u,Store.put]))⟩

end BandTape
end DCH.Unified.Merger.MergerInit
