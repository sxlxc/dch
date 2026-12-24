module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TipRun
import Mathlib.Tactic

/-! Detect and shorten the unique missing tip directly on the classified
edit bank. Extra registers retain the old cut pointer and a pair of
equal pointers in the singleton case. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}

open TieBookWrapper (Row)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
variable {g : Heap} {m : Tip.Scratch} {u' : Loc}

open Probe (TableWidth TableMem)
open Tip (Register Scratch)
variable {y : TableMem} {i : ℕ}

def init : Step 8 10 := .seq (.copy 5 0) (.clear 4)
def attempt (east : Bool) : Routine 8 10 :=
  .seq 4 (init.toRoutine 4) (ifEq 0 4 (.skip 8 10) (run east))
def cost := 3+1+(fee+1)

def Tried (w : Work root I J K G u b flip p xs h f s out) (east : Bool)
    (g : Heap) (t : Scratch) :=
  Tip.Matches w east (t.reg 0) ∧ t.heap.keys = g.keys ∧ (t.reg 0 = .nil → t.heap = g) ∧
    ∀ i, t.reg 0 = .ptr i →
      ∃ c l r v, c ∈ w.data.cuts b ∧ c.addr = i ∧ AtTip w east c ∧
        Place w.data b east c l r v ∧ Result w.data b east c v g t

theorem attempt_runs (old : Chords w.x b) (edit : PerturbedEdit I K b p xs J G flip)
    (answer : Tip.Matches w east (m.reg 5))
    (sub : ∀ i, m.reg 5 = .ptr i → CertRefine.Seed.Contains w.ext m.heap) :
    ∃ t, (attempt east).Runs m t cost m.size ∧ Tried w east m.heap t := by
  let a := (m.put 0 (m.reg 5)).put 4 .nil
  have saved : (init.toRoutine 4).Runs m a 3 m.size :=
    (Step.sound (s:=m) (t:=a) init 4 (by rfl)).1
  have ptr : a.reg 0 = m.reg 5 := by rfl
  rcases answer.1 with miss|⟨i,hit⟩
  · have same := ptr.trans miss
    have done := ifEq_true (x:=0) (y:=4) (Q:=run east) (s:=a) same (Routine.skip_runs a)
    refine ⟨a,(Routine.seq_runs _ saved done).mono (by unfold cost;omega)
      (max_le le_rfl (max_le le_rfl le_rfl)),by rw [ptr];exact answer,rfl,fun _ => rfl,?_⟩
    simp [same]
  have key := ptr.trans hit
  have ne : a.reg 0 ≠ a.reg 4 := by rw [key];change Word.ptr i ≠ .nil; simp
  obtain ⟨t,c,l,r,v,go,mc,addr,tip,pos,res⟩ :=
    run_detected (m:=a) w old edit (sub _ hit) (hit ▸ answer) key
  have done := ifEq_false (P:=Routine.skip 8 10) ne go
  have eq := res.1.trans (congrArg Word.ptr addr)
  refine ⟨t,(Routine.seq_runs _ saved done).mono le_rfl (max_le le_rfl (max_le le_rfl le_rfl)),
    by rw [eq,←hit];exact answer,res.2.2.1,by simp [eq],?_⟩
  intro j hj
  obtain rfl := Word.ptr.inj (eq.symm.trans hj)
  exact ⟨c,l,r,v,mc,addr,tip,pos,res⟩

def applyBoth : Routine (TableWidth+8+8) 10 :=
  Banks.join (RegisterMap.program (attempt false) (Banks.right TableWidth 8)) (attempt true) 4
def program := Routine.seq (Banks.right (TableWidth+8) 8 4) Tip.check applyBoth
def time := Tip.time+1+(cost+1+cost)

theorem program_runs (a : Enclosed w t) (start : y.base.base.base = record t w.a.pivot)
    (old : Chords w.x b) (edit : PerturbedEdit I K b p xs J G flip)
    (l r : Register) :
    ∃ u v : Scratch, program.Runs ((y.extend l).extend r)
      (Banks.store (y.extend u.reg).reg v.reg v.heap) time y.size ∧
      Tried w false y.heap u ∧ Tried w true u.heap v ∧
      (u.reg 0 = .nil ∨ v.reg 0 = .nil) ∧ v.heap.keys = y.heap.keys := by
  have hp : y.heap = t.heap := congrArg Store.heap start
  have sub : CertRefine.Seed.Contains w.ext y.heap := hp.symm ▸ a.includes_ext
  obtain ⟨lo,hi,check,seen⟩ := Tip.check_runs a start l r
  obtain ⟨u,west,first⟩ := attempt_runs (m:=⟨lo,y.heap⟩) old edit (seen false)
    (fun _ _ => sub)
  have same (ans : Word) (reply : Tip.Matches w true ans) :
      ∀ i, ans = .ptr i → u.reg 0 = .nil := by
    intro i hit
    rcases first.1.1 with miss|⟨j,other⟩
    · exact miss
    obtain ⟨c,mc,tc,_⟩ := (first.1.2 j).mp other
    obtain ⟨q,mq,tq,_⟩ := (reply.2 i).mp hit
    exact (Tip.single w old mc tc mq tq).elim
  obtain ⟨v,east,last⟩ := attempt_runs (m:=⟨hi,u.heap⟩) old edit (seen true) (by
    intro i e
    rw [show (⟨hi,u.heap⟩ : Scratch).heap = y.heap from
      first.2.2.1 (same _ (seen true) _ e)]
    exact sub)
  have both := Banks.runs 4 (Banks.right_runs (a:=y.reg) west) east
  have size : u.size = y.size := congrArg Finset.card first.2.1
  refine ⟨u,v,(Routine.seq_runs _ check both).mono le_rfl
    (max_le le_rfl (max_le le_rfl size.le)),first,last,?_,last.2.1.trans first.2.1⟩
  rcases last.1.1 with miss|⟨i,hit⟩
  · exact Or.inr miss
  exact Or.inl (same _ last.1 _ hit)

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
