module
public import DCH.Unified.Merger.ColumnRay.SimDown
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {H : ℕ} {tree : NTree H} {wall : Bool} {o f : Rows} {x : ℝ} {q : Query}
  {s : StoreCol} {h i : ℕ}

structure Fixed (s t : StoreCol) : Prop where
  heap : t.heap = s.heap
  bank : ∀ j, j ≠ 27 → bankRegs t j = bankRegs s j

theorem Same.fixed {t} (k : Same s t) : Fixed s t := ⟨k.heap,fun _ _ => congrFun k.bank _⟩
theorem Fixed.trans {t u} (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  ⟨b.heap.trans a.heap,fun j e => (b.bank j e).trans (a.bank j e)⟩
theorem Fixed.size {t} (a : Fixed s t) : t.size = s.size := by simp [Store.size,a.heap]
theorem Context.shift {t} (c : Context wall o f x q s) (k : Fixed s t) :
    Context wall o f x q t := by
  refine ⟨c.oracle,?_,k.heap.trans c.heap⟩
  unfold Query.loaded
  rw [k.bank 6 (by decide),k.bank 7 (by decide),k.bank 8 (by decide),k.bank 9 (by decide)]
  exact c.args

def swap : Step R_tp 10 := .ifEq (cell reg4) (cell rNull) .skip (.seqList [
  .copy (cell reg5) (cell reg6),.copy (high 27) (cell reg5),
  .copy (high 27) (cell reg4),.copy (cell reg6) (high 27)])
def round (w : Bool) := Routine.seq (port 27) (machine ascendSim w) (swap.toRoutine (port 27))
def raceCode (w : Bool) := repeatWhileNeq (cell reg4) (cell rNull) (port 27) (round w)
def fee (w : Bool) := price ascendSim w + 12

theorem exchange (ne : s.reg (cell reg4) ≠ s.reg (cell rNull)) :
    ∃ t, (swap.toRoutine (port 27)).Runs s t 8 s.size ∧ Fixed s t ∧
      bankRegs t 27 = s.reg (cell reg5) ∧ t.reg (cell reg4) = bankRegs s 27 ∧
      t.reg (cell reg5) = bankRegs s 27 ∧ t.reg (cell rNull) = s.reg (cell rNull) := by
  let u := (s.put (cell reg6) (s.reg (cell reg5))).put (cell reg5) (bankRegs s 27)
  let t := (u.put (cell reg4) (bankRegs s 27)).put (high 27) (s.reg (cell reg5))
  have ex : swap.exec s = some t := by
    simp (disch := first | apply cells;decide | exact separated _ _)
      [swap,Step.exec,ne,Step.seqList,Store.put,t,u,show bankRegs s 27 = s.reg (high 27) from rfl]
  refine ⟨_,(Step.sound _ _ ex).1,⟨rfl,?_⟩,by change t.reg (high 27) = _;exact Function.update_self ..,?_,?_,?_⟩
  case refine_2 | refine_3 | refine_4 =>
    simp (disch := first | apply cells;decide | exact (separated _ _).symm) [t,u,Store.put]
  intro j h
  have hj : high j ≠ high 27 := Fusion.slots_ne (fun e => h (Fin.ext e))
  change t.reg (high j) = s.reg (high j)
  simp [t,u,Store.put,hj,separated]

theorem raceCode_runs {s : StoreCol} {h i a b j l n : ℕ} (c : Context wall o f x q s) (ctx : SearchCtx tree o x)
    (u : AscendInv tree x a h i (image x s))
    {r : Fin R → Word} (v : AscendInv tree x b j l r) (wait : bankRegs s 27 = r reg5)
    (lh : Limit tree x a h) (lj : Limit tree x b j) (bal : h ≤ j ∧ j ≤ h+1)
    (near : Nat.dist a (predIdx tree.inOrder x) ≤ n ∨ Nat.dist b (predIdx tree.inOrder x) ≤ n) :
    ∃ t k z, (raceCode wall).Runs s t (fee wall*(2*Nat.log 2 n+4-(h+j))) s.size ∧
      Fixed s t ∧ BracketInv tree x k z (image x t) ∧ k ≤ Nat.log 2 n+1 := by
  have cap : h ≤ Nat.log 2 n+1 := by
    unfold Limit at *
    rcases near with m|m <;> have := Nat.log_mono_right (b:=2) m <;> omega
  have ne := mt (guard_eq u.hreg4 u.hnull).mp (by simp)
  obtain ⟨_,ex,br⟩ := searchAscendStep_exec (frame:=∅) ctx u
  obtain ⟨t,one,kt,rfl⟩ := simulate ascendSim c ex
  rcases br with hit|⟨z,next,pow⟩
  · have stop := (guard_eq hit.hreg4 hit.hnull).mpr rfl
    have two : (swap.toRoutine (port 27)).Runs t t 8 t.size :=
      (Step.sound _ _ (by simp [swap,Step.exec,stop])).1
    have run := whileNeq_step (g:=port 27) ne (Routine.seq_runs (port 27) one two) (whileNeq_done stop)
    refine ⟨t,h,i,run.mono ?_ (by rw [kt.size];omega),kt.fixed,hit,cap⟩
    exact le_trans (by unfold fee;omega : _ ≤ fee wall) (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨y,two,ky,at_,g4,g5,nil⟩ := exchange (mt (guard_eq next.hreg4 next.hnull).mp (by simp))
  have pos := ((congrFun kt.bank 27).trans wait).trans v.hreg5
  have inv : AscendInv tree x b j l (image x y) :=
    ⟨v.hle,v.hi,v.hidx',v.hmem,nil.trans next.hnull,image_key ..,g5.trans pos,g4.trans pos⟩
  have lim : Limit tree x a (h+1) := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) pow)
  obtain ⟨w,k,m,loop',kw,out,bound⟩ := raceCode_runs ((c.move kt).shift ky) ctx inv next
    at_ lj lim (by omega) near.symm
  have run := whileNeq_step ne (Routine.seq_runs (port 27) one two) loop'
  refine ⟨w,k,m,run.mono ?_ (by rw [ky.size,kt.size];omega),kt.fixed.trans (ky.trans kw),out,bound⟩
  rw [show 2*Nat.log 2 n+4-(h+j) = (2*Nat.log 2 n+4-(j+(h+1)))+1 by omega,Nat.mul_succ]
  unfold fee;omega
termination_by 2*H+2-(h+j)
decreasing_by have := u.hle;have := v.hle;omega

end DCH.Unified.Merger.ColumnRay.Exact
