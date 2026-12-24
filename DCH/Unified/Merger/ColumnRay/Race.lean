module
public import DCH.Unified.Merger.ColumnRay.Descent
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

abbrev small (s : Splitter.Mem) := s.base (R:=24) (K:=8)
def flip : Splitter.Micro := .ifEq 4 22 .skip
  (.seqList [.copy 5 27,.copy 26 5,.copy 26 4,.copy 27 26])
def roundCode : Splitter.Code := .seq 23 ((searchAscendStep.toRoutine rGuard).bank 8)
  (flip.toRoutine 23)
def race := repeatWhileNeq 4 22 23 roundCode
def roundFee := searchAscendStep.cost + 12
def Kept (s t : Splitter.Mem) := ∀ i : Fin 32, 24 ≤ i.val → i ≠ 26 → i ≠ 27 → t.reg i = s.reg i

variable {s : Splitter.Mem} {H : ℕ} {tree : NTree H} {o f : Rows} {x : ℝ}

theorem bank {p : Prog24} {r : Fin R → Word} {k : ℕ}
    (eq : s.heap = o ∪ f)
    (run : p.Runs ⟨(small s).reg,o ∪ f⟩ ⟨r,o ∪ f⟩ k (o ∪ f).keys.card) :
    ∃ t : Splitter.Mem, (p.bank 8).Runs s t k s.size ∧ t.heap = s.heap ∧ (small t).reg = r ∧
      ∀ i : Fin 32, 24 ≤ i.val → t.reg i = s.reg i := by
  rw [←eq] at run
  have br := p.bank_runs (s.extra (R:=24) (K:=8)) run
  rw [show (Store.mk (small s).reg s.heap).extend (s.extra (R:=24) (K:=8)) = s from
    Store.extend_base (R:=24) (K:=8) _] at br
  refine ⟨_,br,rfl,congrArg Store.reg (Store.base_extend ..),?_⟩
  intro i hi
  let j : Fin 8 := ⟨i.val-24,by omega⟩
  have e : i = Fin.natAdd 24 j := Fin.ext (by simp [j];omega)
  rw [e]
  exact Fin.addCases_right (motive:=fun _ => Word) (left:=r) (right:=s.extra (R:=24) (K:=8)) j

def Limit (tree : NTree H) (x : ℝ) (idx h : ℕ) :=
  h ≤ Nat.log 2 (Nat.dist idx (predIdx tree.inOrder x)) + 1

theorem race_runs {s : Splitter.Mem} {a b h j i m n : ℕ} (ctx : SearchCtx tree o x) (eq : s.heap = o ∪ f)
    (u : AscendInv tree x a h i (small s).reg)
    {r : Fin R → Word} (v : AscendInv tree x b j m r) (wait : s.reg 26 = r reg5)
    (lh : Limit tree x a h) (lj : Limit tree x b j) (bal : h ≤ j ∧ j ≤ h+1)
    (near : Nat.dist a (predIdx tree.inOrder x) ≤ n ∨ Nat.dist b (predIdx tree.inOrder x) ≤ n) :
    ∃ t k z, race.Runs s t (roundFee*(2*Nat.log 2 n+4-(h+j))) s.size ∧ t.heap = s.heap ∧
      Kept s t ∧ BracketInv tree x k z (small t).reg ∧ k ≤ Nat.log 2 n + 1 := by
  have cap : h ≤ Nat.log 2 n+1 := by
    unfold Limit at *
    rcases near with l|l <;> have := Nat.log_mono_right (b:=2) l <;> omega
  have go : s.reg 4 ≠ s.reg 22 := by
    change (small s).reg reg4 ≠ (small s).reg rNull;rw [u.hreg4,u.hnull];simp
  obtain ⟨r',ex,br⟩ := searchAscendStep_exec (frame:=f) ctx u
  have call := (searchAscendStep.sound rGuard ex).1
  rw [searchAscendStep_allocs,Nat.add_zero] at call
  obtain ⟨t,one,ht,rt,save⟩ := bank eq call
  have sz : t.size = s.size := by rw [Store.size,ht];rfl
  rcases br with hit|⟨z,next,pow⟩
  · rw [←rt] at hit
    have stop : t.reg 4 = t.reg 22 := hit.hreg4.trans hit.hnull.symm
    have two : (flip.toRoutine 23).Runs t t 8 t.size :=
      (Step.sound _ _ (Step.exec_ifEq_true (a:=.skip)
        (b:=.seqList [.copy 5 27,.copy 26 5,.copy 26 4,.copy 27 26]) stop rfl)).1
    have run := whileNeq_step (g:=23) go (Routine.seq_runs 23 one two) (whileNeq_done stop)
    refine ⟨t,h,i,run.mono ?_ (by rw [sz];omega),ht,fun i hi _ _ => save i hi,hit,cap⟩
    exact le_trans (by unfold roundFee;omega : _ ≤ roundFee) (Nat.le_mul_of_pos_right _ (by omega))
  rw [← rt] at next
  have more : t.reg 4 ≠ t.reg 22 := by
    change (small t).reg reg4 ≠ (small t).reg rNull;rw [next.hreg4,next.hnull];simp
  let y := (((t.put 27 (t.reg 5)).put 5 (t.reg 26)).put 4 (t.reg 26)).put 26 (t.reg 5)
  have two : (flip.toRoutine 23).Runs t y 8 t.size :=
    (Step.sound _ _ (by simp +decide [flip,Step.exec,Step.seqList,more,y,Store.put])).1
  have pos : t.reg 26 = r reg5 := (save 26 (by decide)).trans wait
  have inv : AscendInv tree x b j m (small y).reg :=
    ⟨v.hle,v.hi,v.hidx',v.hmem,next.hnull,next.hkey,pos.trans v.hreg5,pos.trans v.hreg5⟩
  have lim : Limit tree x a (h+1) := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) pow)
  obtain ⟨w,k,l,loop,hw,keep,out,bound⟩ :=
    race_runs ctx (s:=y) (ht.trans eq) inv next rfl lj lim (by omega) near.symm
  have run := whileNeq_step go (Routine.seq_runs 23 one two) loop
  have sy : y.size = t.size := rfl
  refine ⟨w,k,l,run.mono ?_ (by rw [sy,sz];omega),hw.trans ht,?_,out,bound⟩
  · rw [show 2*Nat.log 2 n+4-(h+j) = (2*Nat.log 2 n+4-(j+(h+1)))+1 by omega,Nat.mul_succ]
    unfold roundFee;omega
  intro i hi e g
  rw [keep i hi e g,←save i hi]
  simp [y,Store.put,e,g,show i ≠ 4 by omega,show i ≠ 5 by omega]
termination_by 2*H+2-(h+j)
decreasing_by have := u.hle; have := v.hle;omega

end DCH.Unified.Merger.ColumnRay
