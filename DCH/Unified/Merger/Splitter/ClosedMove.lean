module
public import DCH.Unified.Merger.Splitter.ClosedCursor
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.ClosedTree
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut CertRefine
open OracleArray.ProbeTree ProtectedSearch
open scoped Classical

open Replay (Cursor Choice)
def Finished (s : Mem) (xs : List Item) (cur : Cursor) : Choice → Prop
  | .found i => s.reg 29 = .nil ∧ s.reg 21 = ptr xs i ∧ s.reg 15 = num i
  | .pause => s.reg 29 = .nil ∧ s.reg 21 = .nil ∧ Ready s xs cur
  | .next next => s.reg 29 ≠ .nil ∧ Raw s xs next

structure Fixed (s t : Mem) : Prop where
  heap : t.heap = s.heap
  reg : ∀ i : Fin 32, i = 0 ∨ i = 4 ∨ i = 5 ∨ (24 ≤ i.val ∧ i ≠ 29) → t.reg i = s.reg i

variable {s t u : Mem} {xs : List Item} {p : ℕ} {a f : Rows} {cur : Cursor}
  {c : ProtectedColoring xs.length} {oracle : Program} {cost : ℕ}

theorem Fixed.trans (k : Fixed s t) (l : Fixed t u) : Fixed s u :=
  ⟨l.heap.trans k.heap,fun i h => (l.reg i h).trans (k.reg i h)⟩
theorem Fixed.size (k : Fixed s t) : t.size = s.size := by rw [Store.size,k.heap];rfl
theorem Preserved.fixed (k : Preserved s t) : Fixed s t :=
  ⟨k.heap,fun i hi => k.reg i (by omega)⟩
theorem Fixed.rep (k : Fixed s t) (o : OpenTreeRep s xs p a f) :
    OpenTreeRep t xs p a f :=
  ⟨by rw [k.reg 0 (by decide)];exact o.shape,k.heap.trans o.heap,o.disj,
    (k.reg 24 (by decide)).trans o.left,(k.reg 25 (by decide)).trans o.right,
    (k.reg 26 (by decide)).trans o.count,(k.reg 27 (by decide)).trans o.null,
    (k.reg 28 (by decide)).trans o.unit⟩

def Outcome (code : Program) (s : Mem) (xs : List Item) (cur : Cursor) (w : ℕ) (x : Choice) :=
  ∃ t, Run code s t w s.size ∧ Fixed s t ∧ Finished t xs cur x

def dispatch (l r : Program) := branch 29 27 (liftCode (.skip 32 10)) (branch 29 28 r l)
def dispatchResult (l r : Choice) : Action → Choice
  | .found i => .found i
  | .suspend => .pause
  | .left => l
  | .right => r

theorem dispatch_runs {l r : Program} {j w : ℕ} {act : Action} {x y : Choice}
    (z : s.reg 27 = .nil) (one : s.reg 28 = .scalar 1) (a : Ready s xs cur)
    (seen : Seen s (ptr xs) j act)
    (left : act = .left → Outcome l s xs cur w x)
    (right : act = .right → Outcome r s xs cur w y) :
    Outcome (dispatch l r) s xs cur (w+2) (dispatchResult x y act) := by
  cases act with
  | found i | suspend =>
    refine ⟨s,(Run.yes (q:=branch 29 28 r l) (seen.dir.trans z.symm)
      (lifted (Routine.skip_runs s))).mono (by omega) (by simp),⟨rfl,fun _ _ => rfl⟩,seen.dir,seen.item,?_⟩
    first | exact a | exact seen.index
  | left =>
    obtain ⟨t,go,k,out⟩ := left rfl
    have dir : s.reg 29 = .scalar 0 := seen.dir
    exact ⟨t,(Run.no (i:=29) (j:=27) (by simp [dir,z]) (Run.no (i:=29) (j:=28)
      (by simp [dir,one]) go)).mono le_rfl (by simp),k,out⟩
  | right =>
    obtain ⟨t,go,k,out⟩ := right rfl
    have dir : s.reg 29 = .scalar 1 := seen.dir
    exact ⟨t,(Run.no (i:=29) (j:=27) (by simp [dir,z]) (Run.yes (dir.trans one.symm) go)).mono
      le_rfl (by simp),k,out⟩

def goLeft := ops [.ar .sub 10 28 7,.micro (.clear 8)]
def goRight (j : Fin 32) := ops [.ar .add j 28 6,.micro (.copy 17 9),.micro (.clear 8)]
def goCenter := ops [.ar .add 10 28 6,.ar .sub 12 28 7,.micro (forward 11 9)]

variable {l h j k w : ℕ} {mode : Word}
theorem left_runs (b : Bracket s xs l h mode) (x : PairAt s xs j)
    (one : s.reg 28 = .scalar 1) (dir : s.reg 29 = tag .left) (pos : 0 < j) (le : 3 ≤ w) :
    Outcome (liftCode goLeft.code) s xs cur w (.next (.narrow l (j-1))) := by
  let v := (s.put 7 (num (j-1))).put 8 .nil
  have run : goLeft.code.Runs s v 3 s.size := by
    apply Op.sound
    simp [goLeft,ops,Op.eval,Step.exec,Assignment.eval,Arithmetic.eval,x.rank,one,v,num,Nat.cast_sub pos]
  refine ⟨v,(lifted run).mono le le_rfl,⟨rfl,fun i hi => ?_⟩,?_,?_,?_,?_,?_⟩
  · simp [v,Store.put,Function.update_of_ne (show i ≠ 7 by omega),Function.update_of_ne (show i ≠ 8 by omega)]
  all_goals simp +decide [v,Store.put,b.low,b.finger,dir,tag]

theorem right_runs_move {i : Fin 32} (b : Bracket s xs l h mode) (x : s.reg i = num j)
    (one : s.reg 28 = .scalar 1) (seen : Seen s (ptr xs) j .right) (le : 5 ≤ w) :
    Outcome (liftCode (goRight i).code) s xs cur w (.next (.narrow (j+1) h)) := by
  let v := ((s.put 6 (num (j+1))).put 9 (ptr xs (j+1))).put 8 .nil
  have run : (goRight i).code.Runs s v 5 s.size := by
    apply Op.sound
    simp +decide [goRight,ops,Op.eval,Step.exec,Assignment.eval,Arithmetic.eval,x,one,v,num,Store.put,seen.next]
  refine ⟨v,(lifted run).mono le le_rfl,⟨rfl,fun i hi => ?_⟩,?_,?_,?_,?_,?_⟩
  · simp [v,Store.put,Function.update_apply];split_ifs <;> first | rfl | omega
  all_goals simp +decide [v,Store.put,b.high,seen.dir,tag]

theorem center_runs (o : OpenTreeRep s xs p a f) (x : PairAt s xs j)
    (m : s.reg 8 = .scalar 1) (y : s.reg 12 = num k)
    (dir : s.reg 29 = tag .left) (pos : 0 < k) (hi : j ≤ xs.length) (z : ℕ) :
    Outcome (liftCode goCenter.code) s xs cur 6 (.next (.grow (j+1) (k-1) z)) := by
  let u := (s.put 6 (num (j+1))).put 7 (num (k-1))
  have fv := forward_runs (s:=u) (x:=11) (y:=9) o.links hi
    (by simp +decide [u,Store.put,x.finger]) (by simp +decide [u,Store.put,o.left])
    (by simp +decide [u,Store.put,o.null])
  have run : goCenter.code.Runs s (u.put 9 (ptr xs (j+1))) 6 s.size := by
    apply Op.sound
    rw [goCenter,ops,Op.eval] <;> try exact List.cons_ne_nil _ _
    have first : (Op.ar .add 10 28 6).eval s = some (s.put 6 (num (j+1))) := by
      simp [Op.eval,Assignment.eval,Arithmetic.eval,x.rank,o.unit,num]
    rw [first]
    have second : (Op.ar .sub 12 28 7).eval (s.put 6 (num (j+1))) = some u := by
      simp +decide [Op.eval,Assignment.eval,Arithmetic.eval,y,o.unit,num,u,Store.put,Nat.cast_sub pos]
    simp only [Option.bind_some,ops,Op.eval] at second ⊢
    rw [second];exact fv
  refine ⟨_,lifted run,⟨rfl,fun i hi => ?_⟩,?_,?_,?_,?_,?_⟩
  · simp [u,Store.put,Function.update_apply];split_ifs <;> first | rfl | omega
  all_goals simp +decide [u,Store.put,m,dir,tag]

end DCH.Unified.Merger.Splitter.ClosedTree
