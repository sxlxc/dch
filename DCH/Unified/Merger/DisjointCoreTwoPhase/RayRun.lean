module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RayLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open PerturbCmp SymbolicApply
open FingerTree24Mut (Step)
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
namespace Scan

variable {s : Splitter.Mem} {ray : SymShortcut} {back : Bool}
    {stop cur : Word} {vs : List TaggedPoint} {f : Heap}

def exit (ray : SymShortcut) : List TaggedPoint → Word → Word
  | [], b => b
  | v::vs, _ => if strictlyAbove v ray then exit ray vs (.scalar 1) else .nil

def lastAt (h : Heap) (back : Bool) (ray : SymShortcut) :
    List TaggedPoint → Word → Word → Word
  | [], _, prev => prev
  | v::vs, .ptr i, _ =>
    if strictlyAbove v ray then lastAt h back ray vs (field h i (link back)) (.ptr i)
    else .ptr i
  | _::_, _, _ => .nil

/-- Field 3 of the working registers holds the last tested locator.
Register 1 advances even on the final failed comparison. -/
theorem loop_runs (path : Path f back stop cur vs) (heap : Seed.Contains f s.heap) (pos : s.reg 1 = cur)
    (line : Color.Stored (s.extend (fun _ => .nil)) 4 ray)
    (end_ : s.reg 5 = stop) (nil : s.reg 27 = .nil) (go : s.reg 29 ≠ .nil) :
    ∃ t w, Run (loop back) s t w s.size ∧ Keep s t ∧
      Path f back stop (t.reg 1) (rest ray vs) ∧ t.reg 29 = .nil ∧
      t.reg 2 = exit ray vs (s.reg 2) ∧
      t.reg 3 = lastAt s.heap back ray vs cur (s.reg 3) ∧
      w + fee*(rest ray vs).length ≤ fee*vs.length + 5 := by
  induction path generalizing s with
  | done =>
    let t := s.put 29 .nil
    have h : ((Step.clear 29 : Splitter.Micro).toRoutine 27).Runs s t 1 s.size :=
      (Step.sound _ _ rfl).1
    have first : Run (body back) s t 2 s.size :=
      (Run.yes (pos.trans end_.symm) (lifted h)).mono le_rfl (by simp)
    have done_ : t.reg 29 = t.reg 27 := by simp +decide [t,Store.put,nil]
    have sz : t.size = s.size := rfl
    have ne : s.reg 29 ≠ s.reg 27 := nil.symm ▸ go
    refine ⟨t,_,(moreLoop ne first (doneLoop done_)).mono le_rfl (by omega),
      ⟨rfl,fun _ _ _ _ n => Function.update_of_ne n ..⟩,?_,by simp [t,Store.put],rfl,rfl,by simp [rest]⟩
    rw [show t.reg 1 = stop from pos];exact .done
  | @step i a r v vs more lk pay pt tail ih =>
    have ne : s.reg 29 ≠ s.reg 27 := nil.symm ▸ go
    obtain ⟨row,read,h⟩ := pt
    have run := body_runs back more pos (heap _ _ lk) (pay.mono heap) (v:=v) ⟨row,heap _ _ read,h⟩ line end_ nil
    have minFee : 10 ≤ fee := by unfold fee;omega
    have readLink : field s.heap i (link back) = r (link back) := by
      simp [field,heap _ _ lk]
    rw [lastAt,readLink]
    cases e : strictlyAbove v ray <;> rw [e] at run
    · let t := result s false (r (link back))
      have done_ : t.reg 29 = t.reg 27 := by simp +decide [t,result,Store.put,nil]
      have sz : t.size = s.size := rfl
      change Run _ _ t _ _ at run
      rw [rest,exit,ite_eq_right (by simp [e]),ite_eq_right (by simp [e])]
      refine ⟨t,_,(moreLoop ne run (doneLoop done_)).mono le_rfl (by omega),⟨rfl,?_⟩,
        tail,rfl,rfl,by simp [result,t,Store.put,pos],by rw [List.length_cons,Nat.mul_succ];omega⟩
      intro j x y z d
      simp [t,result,Store.put,x,y,z,d]
    let t := result s true (r (link back))
    have sz : t.size = s.size := rfl
    change Run _ _ t _ _ at run
    obtain ⟨u,k,go',⟨hp,keep⟩,out,done_,ans,last,cost⟩ := ih (s:=t) heap rfl line end_ nil go
    rw [rest,exit,ite_eq_left e,ite_eq_left e]
    refine ⟨u,_,(moreLoop ne run go').mono le_rfl (by omega),⟨hp,?_⟩,
      out,done_,ans,by rw [← pos]; exact last,by rw [List.length_cons,Nat.mul_succ];omega⟩
    intro j x y z d
    rw [keep j x y z d]
    simp [t,result,Store.put,x,y,z]

end Scan

end DCH.Unified.Merger.DisjointCoreTwoPhase
