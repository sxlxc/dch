module
public import DCH.Unified.Merger.Splitter.ClosedSeek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

def front (l h : ℕ) := min h (l+l)
def back (l h : ℕ) := min h (max (front l h+1) (h-l))
def mid (l h : ℕ) := l+(h-l)/2

structure Bracket (s : Mem) (xs : List Item) (l h : ℕ) (mode : Word) : Prop where
  low : s.reg 6 = num l
  high : s.reg 7 = num h
  modeEq : s.reg 8 = mode
  finger : s.reg 9 = ptr xs l

structure PairAt (s : Mem) (xs : List Item) (j : ℕ) : Prop where
  rank : s.reg 10 = num j
  finger : s.reg 11 = ptr xs j

def Ready (s : Mem) (xs : List Item) : Replay.Cursor → Prop
  | .narrow l h => Bracket s xs l h .nil ∧ PairAt s xs (mid l h)
  | .grow l h _ => Bracket s xs l h (.scalar 1) ∧ PairAt s xs (front l h) ∧
      s.reg 12 = num (back l h) ∧ s.reg 13 = ptr xs (back l h)

def startSeek := ops [.micro (.copy 6 10),.micro (.copy 9 11),.ar .add 6 6 15,
  .micro (.ifEq 8 27 .skip (.ifLt 7 15 (.copy 7 14) (.copy 15 14))),
  .ar .add 15 28 15]
def leftGoal := ops [.ar .add 14 14 14]
def centerGoal := ops [.ar .add 6 7 14]
def rightGoal := ops [.ar .sub 7 6 14,.ar .add 10 28 15,
  .micro (.ifLt 14 15 (.copy 15 14) (.copy 14 14)),.micro (.ifLt 7 14 (.copy 7 14) (.copy 14 14)),
  .micro (.copy 26 12),.micro (.copy 25 13)]

def seekCode := Routine.seq 27 startSeek.code <|
  Routine.seq 27 (Routine.branch (.equal 8 27) centerGoal.code leftGoal.code) advanceLoop
def prepareCode := Routine.seq 27 seekCode <|
  Routine.branch (.equal 8 27) (.skip 32 10) (Routine.seq 27 rightGoal.code retreatLoop)

variable {s t : Mem} {xs : List Item} {l h : ℕ} {mode : Word} {p : ℕ} {a f : Rows}
theorem Bracket.keep (x : Bracket s xs l h mode) (k : Keep 10 s t) : Bracket t xs l h mode :=
  ⟨(k.reg 6 (by decide)).trans x.low,(k.reg 7 (by decide)).trans x.high,
    (k.reg 8 (by decide)).trans x.modeEq,(k.reg 9 (by decide)).trans x.finger⟩

theorem Keep.openRep {n} (k : Keep n s t) (pos : 0 < n) (r : OpenTreeRep s xs p a f) :
    OpenTreeRep t xs p a f :=
  ⟨by rw [k.reg 0 (by simp;omega)];exact r.shape,k.heap.trans r.heap,r.disj,
    (k.reg 24 (by omega)).trans r.left,(k.reg 25 (by omega)).trans r.right,
    (k.reg 26 (by omega)).trans r.count,(k.reg 27 (by omega)).trans r.null,
    (k.reg 28 (by omega)).trans r.unit⟩

def target (l h : ℕ) (mode : Word) := if mode = .nil then l+h else 2*front l h

theorem seek_runs (o : OpenTreeRep s xs p a f) (r : Bracket s xs l h mode)
    (ord : l ≤ h) (hi : h ≤ xs.length) :
    let j := if mode = .nil then mid l h else front l h
    ∃ t, seekCode.Runs s t (10*(j-l)+20) s.size ∧ Keep 10 s t ∧ PairAt t xs j := by
  let j := if mode = .nil then mid l h else front l h
  let v := ((s.put 10 (num l)).put 11 (ptr xs l)).put 15 (num (l+l))
  let u := (if mode = .nil then v else v.put 14 (num (front l h))).put 15 (num (2*l+1))
  have init : startSeek.code.Runs s u 11 s.size := by
    apply Op.sound
    by_cases m : mode = .nil <;> by_cases lt : h < l+l <;>
      simp +decide [startSeek,ops,Op.eval,Step.exec,Assignment.eval,Arithmetic.eval,u,v,Store.put,
        r.low,r.high,r.modeEq,r.finger,o.unit,o.null,m,num,front,two_mul,
        min_def,show ((h : ℝ) < l+l) = (h < l+l) by norm_cast,lt] <;> split <;> simp_all <;> first | omega | rw [show h = l+l by omega,Nat.cast_add]
  have ku : Keep 10 s u := by
    unfold u
    split <;> refine ⟨rfl,fun i hi => ?_⟩ <;>
      simp [v,Store.put,Function.update_of_ne (show i ≠ 10 by omega),
        Function.update_of_ne (show i ≠ 11 by omega),Function.update_of_ne (show i ≠ 14 by omega),
        Function.update_of_ne (show i ≠ 15 by omega)]
  let w := u.put 14 (num (target l h mode))
  have kw : Keep 10 s w := ku.trans (m:=10)
    ⟨rfl,fun i hi => by simp [w,Store.put,Function.update_of_ne (show i ≠ 14 by omega)]⟩ le_rfl
  have goal : (Routine.branch (.equal 8 27) centerGoal.code leftGoal.code).Runs u w 2 u.size := by
    have m := (r.keep ku).modeEq
    have z := (ku.reg 27 (by decide)).trans o.null
    by_cases e : mode = .nil
    · have run : centerGoal.code.Runs u w 1 u.size := by
        apply Op.sound
        simp [centerGoal,ops,Op.eval,Assignment.eval,Arithmetic.eval,(r.keep ku).low,
          (r.keep ku).high,w,target,e,num]
      exact (Routine.branch_runs (b:=true) (c:=.equal 8 27) (Q:=leftGoal.code)
        (by simp [Comparison.target,m,z,e]) run).mono le_rfl (by simp)
    · have run : leftGoal.code.Runs u w 1 u.size := by
        apply Op.sound
        simp +decide [leftGoal,ops,Op.eval,Assignment.eval,Arithmetic.eval,w,target,e,num,u,Store.put,two_mul]
      exact (Routine.branch_runs (b:=false) (c:=.equal 8 27) (P:=centerGoal.code)
        (by simp [Comparison.target,m,z,e]) run).mono le_rfl (by simp)
  have lim : l ≤ j ∧ j ≤ h ∧ 2*j ≤ target l h mode ∧ target l h mode ≤ 2*j+1 := by
    unfold j target mid front
    split <;> omega
  have ow := kw.openRep (by decide) o
  obtain ⟨t,run,k,x,y⟩ := advance_runs ow.links lim.1 (lim.2.1.trans hi) lim.2.2
    (by unfold w u;split <;> simp +decide [v,Store.put])
    (by unfold w u;split <;> simp +decide [v,Store.put])
    (by simp [w,Store.put]) (by simp +decide [w,u,Store.put]) ow.left ow.null ow.unit
  exact ⟨t,(Routine.seq_runs 27 init (Routine.seq_runs 27 goal run)).mono (by unfold j at *;omega)
    (by rw [kw.size,ku.size];simp),kw.trans k le_rfl,x,y⟩


theorem right_runs (o : OpenTreeRep s xs p a f) (r : Bracket s xs l h (.scalar 1))
    (x : PairAt s xs (front l h)) (ord : l ≤ h) (edge : xs.length = h+l) :
    ∃ t, (Routine.seq 27 rightGoal.code retreatLoop).Runs s t (5*(xs.length-back l h)+15) s.size ∧
      Keep 12 s t ∧ t.reg 12 = num (back l h) ∧ t.reg 13 = ptr xs (back l h) := by
  let v := ((((s.put 14 (num (h-l))).put 15 (num (front l h+1))).put 14
    (num (back l h))).put 12 (num xs.length)).put 13 (ptr xs xs.length)
  have ex : rightGoal.eval s = some v := by
    have maxeq : max (front l h+1) (h-l) =
        if h-l < front l h+1 then front l h+1 else h-l := by split <;> omega
    have mineq (b : ℕ) : min h b = if h < b then h else b := by split <;> omega
    have comp (x y : ℕ) : ((x : ℝ) < y) = (x < y) := by norm_cast
    have e : ((h : ℝ) - l < ↑(front l h)+1) = (h-l < front l h+1) := by
      rw [←Nat.cast_sub ord,←Nat.cast_succ,comp]
    simp +decide [rightGoal,ops,Op.eval,Step.exec,Assignment.eval,Arithmetic.eval,v,Store.put,
      r.low,r.high,x.rank,o.unit,ptr_last,num,back,maxeq,mineq,e,
      Nat.cast_sub ord]
    split_ifs <;> simp +decide [r.high,num,o.count,o.right,show ((h : ℝ) < ↑(front l h)+1) = (h < front l h+1) by norm_cast,
      show ¬(h : ℝ) < ↑h-l by linarith [Nat.cast_nonneg (α:=ℝ) l]] <;>
      first | omega | (try split <;> simp_all)
    all_goals funext i; by_cases w : i = 14 <;> simp +decide [w,Function.update_apply,o.right,o.count,edge]
  have run : rightGoal.code.Runs s v 13 s.size := Op.sound _ ex
  have k : Keep 12 s v := by
    refine ⟨rfl,fun i hi => ?_⟩
    simp [v,Store.put,Function.update_of_ne (show i ≠ 12 by omega),
      Function.update_of_ne (show i ≠ 13 by omega),Function.update_of_ne (show i ≠ 14 by omega),
      Function.update_of_ne (show i ≠ 15 by omega)]
  obtain ⟨t,loop,kk,out⟩ := retreat_runs (k.openRep (by decide) o).links
    (show back l h ≤ xs.length by unfold back;omega) le_rfl (by unfold back;omega)
    (by simp +decide [v,Store.put]) (by simp [v,Store.put])
    (by simp +decide [v,Store.put]) ((k.reg 28 (by decide)).trans o.unit)
  exact ⟨t,(Routine.seq_runs 27 run loop).mono (by omega) (by rw [k.size];simp),k.trans kk le_rfl,out⟩

end DCH.Unified.Merger.Splitter.ClosedTree
