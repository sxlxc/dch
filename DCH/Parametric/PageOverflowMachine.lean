module

public import DCH.Parametric.PageSplitMachine
import Mathlib.Tactic

/-! Select the one-page or two-page output of a child split from the
physical arity and degree registers, then pack the ordered child stream. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageOverflowMachine
open BTree PointerMachine Merger.Physical.BridgeCode PageEditMachine
open PagePackMachine (Forest)
open scoped Classical

abbrev Mem := PointerMachine.Store 30 4
abbrev Code := Script 30 4

def prepare : Code := ops [.assignment (.copy 26 20),.assignment (.constant 2 29),.assignment (.arithmetic .mul 29 26 29)]
def fstArg : Code := assign (.copy 24 14)
def one : Routine 30 4 := .seq 0 (fstArg.code 0) (.seq 0 (PagePackMachine.pack.bank 10) ((assign (.clear 1) : Code).code 0))
def sndArg : Code := ops [.assignment (.copy 0 28),.assignment (.copy 22 17),.assignment (.copy 25 14)]
def both : Code := ops [.assignment (.copy 0 1),.assignment (.copy 28 0)]
def two : Routine 30 4 := .seq 0 (PageSplitMachine.split.bank 6) (.seq 0 (fstArg.code 0)
  (.seq 0 (PagePackMachine.pack.bank 10) (.seq 0 (sndArg.code 0) (.seq 0 (PagePackMachine.pack.bank 10) (both.code 0)))))
def program : Routine 30 4 := .seq 0 (prepare.code 0) (.branch (.less 27 29) one two)

def Packed {α : Type} (addr : α → ℕ) (s : Mem) : Growth (RecordKeys.Store α) → Prop
  | .one p => ∃ i,s.reg 0=.ptr i ∧ s.reg 1=.nil ∧ Ref addr s.heap p.dir i
  | .two p q => ∃ i j,s.reg 0=.ptr i ∧ s.reg 1=.ptr j ∧ Ref addr s.heap p.dir i ∧ Ref addr s.heap q.dir j

private theorem one_runs {α : Type} (addr : α → ℕ) (s : Mem) (a : RecordKeys.Item α)
    (xs : List (RecordKeys.Item α)) (arity : ℕ) {i w} (fb : Ref addr s.heap (.tip a) i)
    (source : Forest addr s.heap w (xs.map RecordKeys.Page.tip)) (iReg : s.reg 24=.ptr i) (head : s.reg 17=w) :
    ∃ u, one.Runs s u (600*xs.length+16) (s.size+12*xs.length) ∧
      Packed addr u (.one (RecordKeys.Store.pack a xs arity).ret) ∧ Kept s.heap u.heap ∧ u.size≤s.size+12*xs.length := by
  let t := s.put 14 (.ptr i)
  have init : fstArg.exec s=some t := by simp [fstArg,assign,Script.exec,Atom.exec,Assignment.eval,t,iReg]
  obtain ⟨v,j,run,root,rep,keep,sz⟩ := PagePackMachine.store_pack_runs addr (t.base (K:=10)) a xs arity fb source head (fun _ => rfl)
  let b := v.extend (t.extra (K:=10) (R:=20))
  let u := b.put 1 .nil
  have banked := PagePackMachine.pack.bank_runs (t.extra (K:=10) (R:=20)) run
  rw [Store.extend_base] at banked
  have ev : (assign (.clear 1) : Code).exec b=some u := rfl
  have trace := Routine.seq_runs 0 (fstArg.sound 0 init).1 (Routine.seq_runs 0 banked ((assign (.clear 1) : Code).sound 0 ev).1)
  have bs : b.size≤s.size+12*xs.length := sz
  refine ⟨u,trace.mono ?_ ?_,⟨j,root,rfl,rep⟩,keep,bs⟩
  · change 1+1+(600*xs.length+12+1+1)≤_;omega
  · change max s.size (max (s.size+12*xs.length) b.size)≤_;omega

private theorem two_runs {α : Type} (addr : α → ℕ) (s : Mem) (a b : RecordKeys.Item α)
    (xs : List (RecordKeys.Item α)) (g arity : ℕ) {i j w}
    (fa : Ref addr s.heap (.tip a) i) (fb : Ref addr s.heap (.tip b) j)
    (source : Forest addr s.heap w (xs.map RecordKeys.Page.tip))
    (aReg : s.reg 24=.ptr i) (bReg : s.reg 25=.ptr j) (head : s.reg 17=w) (quota : s.reg 20=.scalar (g : ℝ)) :
    ∃ u, two.Runs s u (672*xs.length+80) (s.size+14*xs.length) ∧
      Packed addr u (.two (RecordKeys.Store.pack a (xs.take g) g).ret (RecordKeys.Store.pack b (xs.drop g) (arity+1-g)).ret) ∧
      Kept s.heap u.heap ∧ u.size≤s.size+14*xs.length := by
  let L := xs.take g
  let R := xs.drop g
  obtain ⟨t,lh,rh,split_,lp,rp,low,high,kt,sz⟩ := PageSplitMachine.split_runs addr (s.base (K:=6)) g source head quota
  have tab := PageSplitMachine.split.bank_runs (s.extra (K:=6) (R:=24)) split_
  rw [Store.extend_base] at tab
  simp only [←List.map_take,←List.map_drop,List.length_map] at tab low high sz
  let z := t.extend (s.extra (K:=6) (R:=24))
  let c := z.put 14 (.ptr i)
  have i₁ : fstArg.exec z=some c := by
    simp [fstArg,assign,Script.exec,Atom.exec,Assignment.eval,c,show z.reg 24=.ptr i from aReg]
  obtain ⟨left,k,pr,lval,lr,kl,sl⟩ := PagePackMachine.store_pack_runs addr (c.base (K:=10)) a L g
    (fa.mono kt) low lp (fun _ => rfl)
  have leftRun := PagePackMachine.pack.bank_runs (c.extra (K:=10) (R:=20)) pr
  rw [Store.extend_base] at leftRun
  let v := left.extend (c.extra (K:=10) (R:=20))
  let d := ((v.put 28 (.ptr k)).put 17 rh).put 14 (.ptr j)
  have i₂ : sndArg.exec v=some d := by
    simp [sndArg,ops,Script.exec,Atom.exec,Assignment.eval,d,Store.put,Function.update,
      show v.reg 0=.ptr k from lval,show v.reg 22=rh from rp,show v.reg 25=.ptr j from bReg]
  obtain ⟨right,n,pr',rval,rr,kr,sr⟩ := PagePackMachine.store_pack_runs addr (d.base (K:=10)) b R (arity+1-g)
    ((fb.mono kt).mono kl) (high.mono kl) rfl (fun _ => rfl)
  have rightRun := PagePackMachine.pack.bank_runs (d.extra (K:=10) (R:=20)) pr'
  rw [Store.extend_base] at rightRun
  let m := right.extend (d.extra (K:=10) (R:=20))
  let u := (m.put 1 (.ptr n)).put 0 (.ptr k)
  have result : both.exec m=some u := by
    simp [both,ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put,Function.update,
      show m.reg 0=.ptr n from rval,show m.reg 28=.ptr k from rfl]
  have trace := Routine.seq_runs 0 tab (Routine.seq_runs 0 (fstArg.sound 0 i₁).1 (Routine.seq_runs 0 leftRun
    (Routine.seq_runs 0 (sndArg.sound 0 i₂).1 (Routine.seq_runs 0 rightRun (both.sound 0 result).1))))
  have lengths : L.length+R.length=xs.length := by simp [L,R];omega
  have cz : z.size=s.size+2*L.length := sz
  have vl : v.size≤z.size+12*L.length := sl
  have mr : m.size≤v.size+12*R.length := sr
  refine ⟨u,trace.mono ?_ ?_,⟨k,n,rfl,rfl,lr.mono kr,rr⟩,fun i r lk => kr i r (kl i r (kt i r lk)),?_⟩
  · change 72*L.length+32+1+(1+1+(600*L.length+12+1+(6+1+(600*R.length+12+1+4))))≤_;omega
  · change max (s.size+2*L.length) (max z.size (max (z.size+12*L.length) (max v.size (max (v.size+12*R.length) m.size))))≤_
    omega
  · change m.size≤_;omega

def editedItems {α} (focus : RecordKeys.Page.Focus α) (a b : RecordKeys.Item α) :=
  ((RecordKeys.Page.close focus.path (RecordKeys.Page.link (.tip a) (.tip b))).ret.collect []).ret

/-- Execute the arity decision and the resulting one or two balanced
packs against the ordered children of the repaired focus. -/
theorem overflow_runs {α : Type} (addr : α → ℕ) (s : Mem) (g : ℕ) (st : RecordKeys.Store α)
    (focus : RecordKeys.Page.Focus α) (a b : RecordKeys.Item α) {i j w}
    (fa : Ref addr s.heap (.tip a) i) (fb : Ref addr s.heap (.tip b) j)
    (source : Forest addr s.heap w ((editedItems focus a b).map RecordKeys.Page.tip))
    (aReg : s.reg 24=.ptr i) (bReg : s.reg 25=.ptr j) (head : s.reg 17=w)
    (degree : s.reg 26=.scalar (g : ℝ)) (arity : s.reg 27=.scalar (st.arity : ℝ)) :
    let n := (editedItems focus a b).length
    ∃ u, program.Runs s u (672*n+88) (s.size+14*n) ∧
      Packed addr u (st.repair g focus (.two a b)).ret ∧ Kept s.heap u.heap ∧ u.size≤s.size+14*n := by
  let xs := editedItems focus a b
  let t := ((s.put 20 (.scalar (g : ℝ))).put 29 (.scalar 2)).put 29 (.scalar (2*(g : ℝ)))
  have ev : prepare.exec s=some t := by simp [prepare,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
    t,Store.put,Function.update,degree]
  have f : t.reg 27=.scalar (st.arity : ℝ) := arity
  have d : t.reg 29=.scalar (2*(g : ℝ)) := rfl
  by_cases cond : st.arity<2*g
  · have lt : (st.arity : ℝ)<2*(g : ℝ) := by exact_mod_cast cond
    have test : (Comparison.less 27 29).target t=some true := by simp [Comparison.target,f,d,lt]
    obtain ⟨u,run,rep,keep,sz⟩ := one_runs addr t a xs (st.arity+1) fa source aReg head
    have trace := Routine.seq_runs 0 (prepare.sound 0 ev).1 (Routine.branch_runs (Q:=two) test run)
    refine ⟨u,trace.mono ?_ ?_,?_,keep,?_⟩
    · change 6+1+(600*xs.length+16+1)≤672*xs.length+88;omega
    · change max s.size (max s.size (s.size+12*xs.length))≤s.size+14*xs.length;omega
    · simpa only [RecordKeys.Store.repair,cond,↓reduceIte,editedItems,xs] using rep
    · change u.size≤s.size+12*xs.length at sz
      change u.size≤s.size+14*xs.length;omega
  · have le : 2*(g : ℝ)≤(st.arity : ℝ) := by exact_mod_cast le_of_not_gt cond
    have test : (Comparison.less 27 29).target t=some false := by simp [Comparison.target,f,d,not_lt.mpr le]
    obtain ⟨u,run,rep,keep,sz⟩ := two_runs addr t a b xs g st.arity fa fb source aReg bReg head rfl
    have trace := Routine.seq_runs 0 (prepare.sound 0 ev).1 (Routine.branch_runs (P:=one) test run)
    refine ⟨u,trace.mono ?_ ?_,?_,keep,sz⟩
    · change 6+1+(672*xs.length+80+1)≤672*xs.length+88;omega
    · change max s.size (max s.size (s.size+14*xs.length))≤s.size+14*xs.length;omega
    · simpa only [RecordKeys.Store.repair,cond,↓reduceIte,editedItems,xs] using rep

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.PageOverflowMachine
