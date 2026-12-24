module

public import DCH.Unified.Merger.MergerInit.Walk
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerInit
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter MergerBands SymbolicCreate Overlay PerturbBridge
open FingerTree24Mut (Step)
open scoped Classical

namespace Machine
open DCH.Perturb.Sparse.Physical (encode)

def body := branch 1 8 (lift (rClear 0)) step
def walk := loop 0 8 body

theorem Run.size {p : Code} {s t : Mem} {k n : ℕ} (a : Run p s t k n) : t.size ≤ n :=
  (a (fun _ => .nil)).choose_spec.output_size

theorem Stream.empty {h : Rows 10} {w : Word} (a : Stream h w []) : w = .nil := by cases a;rfl

theorem walk_runs {s : Mem} {f : Rows 10} {A B : List Segment} {es : List Event}
    (c : Config s f A B es) :
    ∃ t, Run walk s t ((rate+3)*(A.length+B.length)+6) (s.size+A.length+B.length) ∧
      Stack f t.heap (t.reg 7) (es ++ contacts A B) ∧
      t.reg 8 = .nil ∧ t.reg 14 = value .gt ∧ t.reg 15 = value .lt ∧ t.reg 9 = s.reg 9 := by
  match A,B with
  | [],_ =>
    have eq : s.reg 0 = .nil := c.left.empty
    exact ⟨s,(done (p:=body) (eq.trans c.nil.symm)).mono (by omega) (by omega),
      by simpa [contacts] using c.out,c.nil,c.pos,c.neg,rfl⟩
  | a::A,[] =>
    have eq : s.reg 1 = .nil := c.right.empty
    obtain ⟨_,_,cur,_⟩ := c.left.peek
    let t := s.put 0 .nil
    have go : Run body s t 2 (max s.size s.size) :=
      cond (b:=true) (by simp [eq,c.nil]) (bank (rClear_runs s 0))
    have stop : t.reg 0 = t.reg 8 := by simp +decide [t,Store.put,c.nil]
    have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,c.nil]
    have sz : t.size = s.size := rfl
    refine ⟨t,(more ne go (done stop)).mono (by omega) (by omega),?_,?_,?_,?_,?_⟩
    all_goals simp +decide [t,Store.put,c.nil,c.pos,c.neg,contacts,c.out]
  | a::A,b::B =>
    obtain ⟨_,_,cur,_⟩ := c.left.peek
    obtain ⟨_,_,next,_⟩ := c.right.peek
    have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,c.nil]
    obtain ⟨u,run,inv,save⟩ := step_runs c
    have sz := run.size
    have go : Run body s u (rate+1) (max s.size (s.size+1)) :=
      cond (b:=false) (by simp [next,c.nil]) run
    rw [contacts]
    by_cases e : before a.2 b.2 = true
    · simp only [e,↓reduceIte] at inv ⊢
      obtain ⟨t,r,out,x,y,z,k⟩ := walk_runs inv
      refine ⟨t,(more ne go r).mono ?_ ?_,by rwa [← List.append_assoc],x,y,z,k.trans save⟩
      · rw [List.length_cons,List.length_cons,show A.length+1+(B.length+1) =
          A.length+(B.length+1)+1 by omega,Nat.mul_succ];omega
      simp only [List.length_cons];omega
    simp only [e,Bool.false_eq_true,↓reduceIte] at inv ⊢
    obtain ⟨t,r,out,x,y,z,k⟩ := walk_runs inv
    refine ⟨t,(more ne go r).mono ?_ ?_,by rwa [← List.append_assoc],x,y,z,k.trans save⟩
    · simp only [List.length_cons,← Nat.add_assoc,Nat.mul_succ];omega
    simp only [List.length_cons];omega
termination_by A.length+B.length
decreasing_by all_goals simp

def init : Step 16 10 := .seqList [.clear 7,.clear 8,.const 1 14,.const (-1) 15]

theorem segments_length (xs : List TaggedPoint) : (segments xs).length = xs.length := by
  induction xs <;> simp_all [segments]

def finiteSweep := seq (lift (init.toRoutine 8)) walk

theorem finiteSweep_runs {s : Mem} {A B : List TaggedPoint}
    (l : Renew.Cursor s.heap (s.reg 0) A) (r : Renew.Cursor s.heap (s.reg 1) B) :
    ∃ t, Run finiteSweep s t ((rate+3)*(A.length+B.length)+14) (s.size+A.length+B.length) ∧
      Stack s.heap t.heap (t.reg 7) (contacts (segments A) (segments B)) ∧ t.reg 9 = s.reg 9 := by
  let u := (((s.put 7 .nil).put 8 .nil).put 14 (value .gt)).put 15 (value .lt)
  have start : Run (lift (init.toRoutine 8)) s u 7 s.size :=
    bank (Step.sound _ _ (by simp [init,Step.seqList,Step.exec,u,value,encode])).1
  have c : Config u s.heap (segments A) (segments B) [] := by
    constructor <;> simp +decide [u,Store.put]
    · exact stream l
    · exact stream r
    exact Stack.empty _
  obtain ⟨t,run,out,_,_,_,save⟩ := walk_runs c
  rw [segments_length,segments_length] at run
  have sz : u.size = s.size := rfl
  exact ⟨t,(start.then run).mono (by omega) (by omega),by simpa using out,
    save.trans (by simp +decide [u,Store.put])⟩

end Machine
end DCH.Unified.Merger.MergerInit
