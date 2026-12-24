module

public import DCH.Unified.Merger.FingerTree24SplitJoin.InnerRound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def innerLoop := repeatWhileNeq reg10 rNull rGuard innerRound
def innerInit : Step R 10 :=
  Step.seqList [.clear rKey,.clear rPay,.clear reg4,.clear reg5,.clear rNull,checkChild]
def disassemble := Routine.seq rGuard (innerInit.toRoutine rGuard) innerLoop

variable {h : ℕ} {v : NTree h} {l r : Wing} {m : Item} {a f : Rows} {g : Reg}

theorem innerLoop_runs {h : ℕ} {v : NTree h} {l r : Wing} {a : Rows} {g : Reg}
    (ac : Active l v r m a)
    (df : a.Disjoint f) (io : Cursor l v r m g) (cond : g reg10 = g rNull ↔ h = 0) :
    ∃ (t : NTree 0) (l' r' : Wing) (b : Rows) (u : Reg) (k : ℕ),
      innerLoop.Runs ⟨g,a ∪ f⟩ ⟨u,b ∪ f⟩ k (splitPeak (contents l v r) f) ∧
      b.Disjoint f ∧ Bottom l' t r' m b ∧ Cursor l' t r' m u ∧
      contents l' t r' = contents l v r ∧
      k + C_pot_split * credits l' t r' ≤
        C_pot_split * credits l v r + innerCost * remaining v + 1 := by
  generalize eqn : remaining v = n
  induction n using Nat.strong_induction_on generalizing h a g l r with
  | _ n ih =>
  cases h with
  | zero =>
    have sz := ac.card df
    have stop : innerLoop.Runs ⟨g,a ∪ f⟩ ⟨g,a ∪ f⟩ 1 (a ∪ f).keys.card := whileNeq_done (cond.mpr rfl)
    exact ⟨v,l,r,a,g,1,stop.mono le_rfl (by omega),df,ac,io,rfl,by omega⟩
  | succ h =>
    have go : g reg10 ≠ g rNull := mt cond.mp (by omega)
    obtain ⟨H,t,l',r',b,w,k,run,db,act,cw,flag,order,le,cost⟩ :=
      innerRound_runs (v := v) ac df io
    obtain ⟨leaf,x,y,c,u,j,tail,dc,bot,cur,ord,hw⟩ := ih (remaining t) (le.trans_le eqn.le) act db cw flag rfl
    rw [order] at tail ord
    have full := whileNeq_step go run tail
    refine ⟨leaf,x,y,c,u,_,full.mono le_rfl ((by have := run.input_size; have := run.output_size; simp only [max_le_iff]; omega)),dc,bot,cur,ord,?_⟩
    have pay := Nat.mul_le_mul_left innerCost (show remaining t + 1 ≤ remaining v from le)
    rw [Nat.mul_succ] at pay
    rw [← eqn]; omega

theorem tree_active (ns : v.NodesStored a v.rootAddr) (nd : v.allAddrs.Nodup)
    (keys : a.keys = v.allAddrs.toFinset) (di : DLLAt a v.allItemAddrs)
    (dl : ∀ i ≤ h, DLLAt a (v.levelAt i))
    (sort : List.Pairwise (· < ·) (v.inOrder.map Item.key)) (mem : m ∈ v.inOrder) :
    Active .empty v .empty m a := by
  have hm : m ∈ contents .empty v .empty := by simpa [contents,Wing.items]
  have low : Wing.empty.bound false m := fun _ hi => (List.not_mem_nil hi).elim
  have high : Wing.empty.bound true m := fun _ hi => (List.not_mem_nil hi).elim
  have eq (d) : forest d .empty v .empty = Band.tree d v := by simp [forest,Wing.band]
  cases h with
  | zero =>
    refine ⟨?_,?_,by intro k hk; simp [Wing.level] at hk,dl _ le_rfl,
      by intro k hk; simp [Wing.level] at hk,low,high,hm⟩
    · rw [eq]; exact ⟨keys,nd,sort,ns,fun _ _ => all_levels _ _ dl _⟩
    · simpa [contents,Wing.items,NTree.allItemAddrs] using di
  | succ d =>
    refine ⟨?_,trivial,trivial,low,high,hm⟩
    rw [eq]
    exact ⟨keys,nd,sort,⟨ns,fun _ _ => all_levels _ _ dl _⟩,di,fun i hi => dl i (by omega)⟩

theorem disassemble_runs (ns : v.NodesStored a v.rootAddr) (nd : v.allAddrs.Nodup)
    (keys : a.keys = v.allAddrs.toFinset) (di : DLLAt a v.allItemAddrs)
    (dl : ∀ i ≤ h, DLLAt a (v.levelAt i))
    (sort : List.Pairwise (· < ·) (v.inOrder.map Item.key)) (mem : m ∈ v.inOrder)
    (df : a.Disjoint f) (gr : g rRoot = .ptr v.rootAddr) (gm : g rItem = .ptr m.addr) :
    ∃ (t : NTree 0) (x y : Wing) (b : Rows) (u : Reg) (k : ℕ),
      disassemble.Runs ⟨g,a ∪ f⟩ ⟨u,b ∪ f⟩ k (splitPeak v.inOrder f) ∧
      b.Disjoint f ∧ Bottom x t y m b ∧ Cursor x t y m u ∧
      contents x t y = v.inOrder ∧
      k + C_pot_split * credits x t y ≤ C_pot_split * v.credit + innerCost * (3*h+3) + 13 := by
  have ac := tree_active ns nd keys di dl sort mem
  let z := Function.update (Function.update (Function.update (Function.update
    (Function.update g rKey Word.nil) rPay Word.nil) reg4 Word.nil) reg5 Word.nil) rNull Word.nil
  have io : Cursor .empty v .empty m z := ⟨gr,gm,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨w,check,cur,flag⟩ := ac.check (f := f) io
  have ex : innerInit.exec ⟨g,a ∪ f⟩ = some ⟨w,a ∪ f⟩ :=
    Step.exec_seq (Step.exec_clear _ _) (Step.exec_seq (Step.exec_clear _ _)
      (Step.exec_seq (Step.exec_clear _ _) (Step.exec_seq (Step.exec_clear _ _)
        (Step.exec_seq (Step.exec_clear _ _) check))))
  obtain ⟨t,x,y,b,u,k,run,db,bot,cu,eq,cost⟩ := innerLoop_runs ac df cur flag
  have or : contents .empty v .empty = v.inOrder := by simp [contents,Wing.items]
  rw [or] at run eq
  have full := Routine.seq_runs rGuard (innerInit.sound rGuard ex).1 run
  refine ⟨t,x,y,b,u,_,full.mono le_rfl ?_,db,bot,cu,eq,?_⟩
  · have az : innerInit.allocs = 0 := rfl
    rw [az,Nat.add_zero]; exact max_le run.input_size le_rfl
  · have co : innerInit.cost = 11 := rfl
    rw [co]
    have pay := Nat.mul_le_mul_left innerCost (show remaining v ≤ 3*h+3 by
      unfold remaining; have := slots_le v; omega)
    simp only [credits,Wing.credit,Nat.zero_add,Nat.add_zero] at cost ⊢
    omega
