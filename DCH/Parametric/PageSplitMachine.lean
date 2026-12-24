module

public import DCH.Parametric.PagePackMachine
import Mathlib.Tactic

/-! The addressed overflow splits the physically ordered child list after
the first degree-many entries. The scanner stops early on short lists,
then restores the prefix order before the two balanced packing passes. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageSplitMachine
open BTree PointerMachine Merger.Physical.BridgeCode PageEditMachine
open PagePackMachine (Forest)
open scoped Classical

abbrev Mem := PointerMachine.Store (20+4) 4
abbrev Code := Script (20+4) 4

def guard_ : Code := .branch (.equal 16 18) (set 19 1) (.branch (.equal 20 23) (set 19 1) (assign (.clear 19)))
def guardWord (w : Word) (k : ℕ) : Word := if w=.nil ∨ k=0 then .scalar 1 else .nil
def Ready (s : Mem) (w a : Word) (k : ℕ) := s.reg 16=w ∧ s.reg 17=a ∧ s.reg 18=.nil ∧
  s.reg 19=guardWord w k ∧ s.reg 20=.scalar (k : ℝ) ∧ s.reg 21=.scalar 1 ∧ s.reg 23=.scalar 0

private theorem guard_exec (s : Mem) (w : Word) (k : ℕ) (head : s.reg 16=w)
    (nil_ : s.reg 18=.nil) (num : s.reg 20=.scalar (k : ℝ)) (zero : s.reg 23=.scalar 0) :
    guard_.exec s=some (s.put 19 (guardWord w k)) := by
  by_cases eq : w=.nil <;> by_cases stop : k=0 <;> simp [guard_,guardWord,Script.exec,Comparison.target,
    Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval,head,nil_,num,zero,eq,stop]

def finishStep : Code := .seq (assign (.arithmetic .sub 20 21 20)) guard_
def step : Routine (20+4) 4 := .seq 0 (PagePackMachine.single.bank 4) (finishStep.code 0)
def scan : Routine (20+4) 4 := .repeatWhile (.equal 19 18) 0 step

private theorem scan_runs {α : Type} (addr : α → ℕ) (s : Mem) (k : ℕ) {w a xs acc}
    (source : Forest addr s.heap w xs) (tail : Forest addr s.heap a acc) (ready : Ready s w a k) :
    ∃ u p q, scan.Runs s u (40*(xs.take k).length+1) (s.size+(xs.take k).length) ∧
      u.reg 16=q ∧ u.reg 17=p ∧ Forest addr u.heap q (xs.drop k) ∧
      Forest addr u.heap p ((xs.take k).reverse++acc) ∧ Kept s.heap u.heap ∧
      u.size=s.size+(xs.take k).length := by
  induction k generalizing s w a xs acc with
  | zero =>
    have no : (Comparison.equal 19 18).target s=some false := by simp [Comparison.target,ready.2.2.1,ready.2.2.2.1,guardWord]
    exact ⟨s,a,w,(Routine.while_done (body:=step) (reg:=0) no).mono (by simp) (by simp),ready.1,ready.2.1,
      by simpa using source,by simpa using tail,fun _ _ h => h,by simp⟩
  | succ k ih =>
    cases source with
    | nil =>
      have no : (Comparison.equal 19 18).target s=some false := by simp [Comparison.target,ready.2.2.1,ready.2.2.2.1,guardWord]
      exact ⟨s,a,.nil,(Routine.while_done (body:=step) (reg:=0) no).mono (by simp) (by simp),ready.1,ready.2.1,
        by simpa using (Forest.nil (addr:=addr) (h:=s.heap)),by simpa using tail,fun _ _ h => h,by simp⟩
    | @cons hd next p i ps lk page more =>
      have active : (Comparison.equal 19 18).target s=some true := by simp [Comparison.target,ready.2.2.1,ready.2.2.2.1,guardWord]
      have small : PagePackMachine.Ready s.base (.ptr hd) a := ⟨ready.1,ready.2.1,ready.2.2.1,by
        change s.reg 19=_;simp [ready.2.2.2.1,guardWord,PagePackMachine.flagWord]⟩
      obtain ⟨m,b,read_,rd,chain,keep,sz⟩ := PagePackMachine.single_run addr s.base lk page tail small
      let v := m.extend s.extra
      have raw := PagePackMachine.single.bank_runs s.extra read_
      rw [Store.extend_base] at raw
      let t := v.put 20 (.scalar (k : ℝ))
      let z := t.put 19 (guardWord next k)
      have dec : (assign (.arithmetic .sub 20 21 20) : Code).exec v=some t := by
        simp [assign,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
          show v.reg 20=.scalar ((k+1 : ℕ) : ℝ) from ready.2.2.2.2.1,
          show v.reg 21=.scalar 1 from ready.2.2.2.2.2.1,t]
      have gd : guard_.exec t=some z := guard_exec t next k rd.1 rd.2.2.1 rfl ready.2.2.2.2.2.2
      have ev : finishStep.exec v=some z := by simp [finishStep,Script.exec,dec,gd]
      have szv : v.size=s.size+1 := sz
      have szz : z.size=s.size+1 := szv
      have now : Ready z next b k := ⟨rd.1,rd.2.1,rd.2.2.1,rfl,rfl,ready.2.2.2.2.2.1,ready.2.2.2.2.2.2⟩
      obtain ⟨u,b',q,rest,cur,ac,out,done_,ku,su⟩ := ih z (more.mono keep) chain now
      have walk := Routine.while_step active (Routine.seq_runs 0 raw (finishStep.sound 0 ev).1) rest
      refine ⟨u,b',q,walk.mono ?_ ?_,cur,ac,out,?_,fun i r lk => ku i r (keep i r lk),?_⟩
      · change 30+1+5+2+(40*(ps.take k).length+1)≤40*((p::ps).take (k+1)).length+1
        simp only [List.take_succ_cons,List.length_cons];omega
      · change max (max s.size (max (s.size+1) v.size)) (max z.size (z.size+(ps.take k).length))≤_
        simp only [List.take_succ_cons,List.length_cons];omega
      · simpa [List.append_assoc] using done_
      · simp only [List.take_succ_cons,List.length_cons];omega

def begin_ : Code := .seq (ops [.assignment (.copy 17 16),.assignment (.clear 17),.assignment (.clear 18),
  .assignment (.constant 1 21),.assignment (.constant 0 23)]) guard_
def turn : Code := .seq (ops [.assignment (.copy 16 22),.assignment (.copy 17 16),.assignment (.clear 17),
  .assignment (.clear 18)]) (.branch (.equal 16 18) (set 19 1) (assign (.clear 19)))

def split : Routine (20+4) 4 := .seq 0 (begin_.code 0) (.seq 0 scan
  (.seq 0 (turn.code 0) (PagePackMachine.reverseLoop.bank 4)))

theorem split_runs {α : Type} (addr : α → ℕ) (s : Mem) (k : ℕ) {w xs}
    (source : Forest addr s.heap w xs) (head : s.reg 17=w) (amount : s.reg 20=.scalar (k : ℝ)) :
    ∃ u l r, split.Runs s u (72*(xs.take k).length+32) (s.size+2*(xs.take k).length) ∧
      u.reg 17=l ∧ u.reg 22=r ∧ Forest addr u.heap l (xs.take k) ∧ Forest addr u.heap r (xs.drop k) ∧
      Kept s.heap u.heap ∧ u.size=s.size+2*(xs.take k).length := by
  let m := ((((s.put 16 w).put 17 .nil).put 18 .nil).put 21 (.scalar 1)).put 23 (.scalar 0)
  let t := m.put 19 (guardWord w k)
  have init : (ops [.assignment (.copy 17 16),.assignment (.clear 17),.assignment (.clear 18),
      .assignment (.constant 1 21),.assignment (.constant 0 23)] : Code).exec s=some m := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,head,m]
  have gd : guard_.exec m=some t := guard_exec m w k rfl rfl amount rfl
  have first : begin_.exec s=some t := by simp [begin_,Script.exec,init,gd]
  have ready : Ready t w .nil k := ⟨rfl,rfl,rfl,rfl,amount,rfl,rfl⟩
  obtain ⟨v,a,b,sc,scur,acc,right,left,ks,sv⟩ := scan_runs addr t k source .nil ready
  let n := (((v.put 22 b).put 16 a).put 17 .nil).put 18 .nil
  let z := n.put 19 (PagePackMachine.flagWord a)
  have startTurn : (ops [.assignment (.copy 16 22),.assignment (.copy 17 16),.assignment (.clear 17),
      .assignment (.clear 18)] : Code).exec v=some n := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,n,Store.put,Function.update,scur,acc]
  have turn_ : turn.exec v=some z := by
    simp only [turn,Script.exec,startTurn,Option.bind_some]
    by_cases eq : a=.nil <;> simp [Script.exec,Comparison.target,show n.reg 16=a from rfl,
      show n.reg 18=.nil from rfl,eq,PagePackMachine.flagWord,Merger.Physical.BridgeCode.set,assign,Atom.exec,Assignment.eval,z]
  have left_ : Forest addr z.base.heap a (xs.take k).reverse := by
    change Forest addr v.heap a _
    simpa using left
  obtain ⟨u,l,rev,end_,out,ku,su⟩ := PagePackMachine.reverse_loop addr z.base left_ .nil
    (show PagePackMachine.Ready z.base a .nil from ⟨rfl,rfl,rfl,rfl⟩)
  have run := PagePackMachine.reverseLoop.bank_runs z.extra rev
  rw [Store.extend_base] at run
  let outM := u.extend z.extra
  have trace := Routine.seq_runs 0 (begin_.sound 0 first).1 (Routine.seq_runs 0 sc (Routine.seq_runs 0 (turn.sound 0 turn_).1 run))
  change v.size=s.size+(xs.take k).length at sv
  have zs : z.size=v.size := rfl
  simp only [List.length_reverse] at su trace
  refine ⟨outM,l,b,trace.mono ?_ ?_,end_.2.1,rfl,?_,right.mono ku,fun i r h => ku i r (ks i r h),?_⟩
  · change 14+1+(40*(xs.take k).length+1+1+(11+1+(32*(xs.take k).length+1)))≤_
    omega
  · change max s.size (max (s.size+(xs.take k).length) (max v.size (z.size+(xs.take k).length)))≤_
    omega
  · change Forest addr u.heap l _
    simpa using out
  · change u.size=_
    change u.size=z.size+_ at su
    omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageSplitMachine
