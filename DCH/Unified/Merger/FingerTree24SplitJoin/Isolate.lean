module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def prepareSweep : Step R 10 :=
  Step.seqList [.clear rNull,.read reg4 prevField reg6,.copy reg4 reg5]

def isolateRoutine := Routine.seq rGuard (prepareSweep.toRoutine rGuard)
  (Routine.branch (.equal reg6 reg4) (sweep false) (sweep true))

variable {H k : ℕ} {tree : NTree H} {m : Item} {a f : Rows}

/-- The branch is still attached vertically. Its node lists and the
remaining node lists are independent at every height through k. -/
structure Isolated (e : Focus tree m k) (a b f : Rows) : Prop where
  disj : b.Disjoint f
  keys : b.keys = a.keys
  nodes : tree.NodesStored b tree.rootAddr
  items : DLLAt b tree.allItemAddrs
  upper : ∀ i ≤ H, k < i → DLLAt b (tree.levelAt i)
  branch : ∀ i ≤ k, DLLAt b (e.sub.levelAt i)
  outside : ∀ i ≤ k, DLLAt b (e.ctx.leftLevel i ++ e.ctx.rightLevel i)

theorem isolateRoutine_runs (e : Focus tree m k) (side : e.onSide) {g : Reg}
    (df : a.Disjoint f) (ns : tree.NodesStored a tree.rootAddr) (nd : tree.allAddrs.Nodup)
    (dl : ∀ i ≤ H, DLLAt a (tree.levelAt i)) (di : DLLAt a tree.allItemAddrs)
    (cur : g reg4 = .ptr e.sub.rootAddr) :
    ∃ b g', isolateRoutine.Runs ⟨g,a ∪ f⟩ ⟨g',b ∪ f⟩ (24 * (k+1) + 9) (a ∪ f).keys.card ∧
      Isolated e a b f ∧ g' reg4 = .ptr e.sub.rootAddr ∧
      g' rRoot = g rRoot ∧ g' rItem = g rItem := by
  obtain ⟨row,hl,_,prev,_⟩ := e.row ns dl nd
  let g0 := Function.update g rNull Word.nil
  let g1 := Function.update g0 reg6 (row prevField)
  let g2 := Function.update g1 reg5 (g reg4)
  have ex : prepareSweep.exec ⟨g,a ∪ f⟩ = some ⟨g2,a ∪ f⟩ :=
    Step.exec_seq (Step.exec_clear _ _) (Step.exec_seq
      (Step.exec_read reg4 prevField reg6 (s := ⟨g0,a ∪ f⟩) cur (lookup_union_owned hl))
      (Step.exec_copy _ _ _))
  have sub : e.sub.NodesStored a (e.ctx.parentOf e.sub.rootAddr) := by
    apply ((NPath.NodesStored_plug ..).mp ?_).2
    rwa [← e.ctx.plug_rootAddr,e.plug]
  let right := decide (e.ctx.leftLevel k ≠ [])
  have edge : (if right then e.ctx.rightLevel k else e.ctx.leftLevel k) = [] := by
    unfold right
    split
    · next h => exact side.resolve_left (of_decide_eq_true h)
    · next h => simpa using h
  have empty := (outside_empty e.ctx right edge).2
  let branch := fun i => e.sub.levelAt i
  let rest := fun i => e.ctx.leftLevel i ++ e.ctx.rightLevel i
  let xs := if right then rest else branch
  let ys := if right then branch else rest
  have lev : ∀ i ≤ k, tree.levelAt i = xs i ++ ys i := by
    intro i hi
    rw [← e.plug,e.ctx.plug_levelAt_le _ hi]
    specialize empty i
    cases hr : right <;> simp [hr] at empty <;> simp [xs,ys,hr,branch,rest,empty]
  have pos : ∀ i ≤ k, (if right then (ys i).head? else (xs i).getLast?) =
      face right (e.sub.levelAt i) := by
    intro i _
    cases hr : right <;> simp [hr,xs,ys,face,branch]
  obtain ⟨b,u,run,hb,save,root,item⟩ := sweep_runs (g := g2) df sub nd lev
    (fun i hi => dl i (hi.trans e.ctx.height_le)) pos cur rfl
  have test : (Comparison.equal reg6 reg4).target (⟨g2,a ∪ f⟩ : Store24) = some (!right) := by
    have eq : g2 reg6 = g2 reg4 ↔ e.ctx.leftLevel k = [] := by
      change row prevField = g reg4 ↔ _
      rw [cur,prev]
    simp [Comparison.target,right,eq]
  have br := Routine.branch_runs (P := sweep false) (Q := sweep true) test
    (show (if !right then sweep false else sweep true).Runs ⟨g2,a ∪ f⟩ ⟨u,b ∪ f⟩
      (sweepCost right (k+1)) (a ∪ f).keys.card from by
        rw [show (if !right then sweep false else sweep true) = sweep right by cases right <;> rfl]
        exact run)
  have full := Routine.seq_runs rGuard (prepareSweep.sound rGuard ex).1 br
  have cuts (i : ℕ) (hi : i ≤ k) : DLLAt b (branch i) ∧ DLLAt b (rest i) := by
    have z := hb.cuts i hi
    cases hr : right <;> simp only [xs,ys,hr,Bool.false_eq_true,↓reduceIte] at z
    · exact z
    · exact z.symm
  refine ⟨b,u,full.mono ?_ ?_,⟨hb.disj,hb.keys,ns.congr (fun i _ => hb.fields i),
    dllAt_of_lookup_eq_on di ?_,?_,fun i hi => (cuts i hi).1,fun i hi => (cuts i hi).2⟩,save.trans cur,root,item⟩
  · have co : prepareSweep.cost = 5 := rfl
    have le : (sweepStep right).cost + 2 ≤ 24 := by cases right <;> decide
    have := Nat.mul_le_mul_right (k+1) le
    rw [co,sweepCost]; omega
  · have az : prepareSweep.allocs = 0 := rfl
    simp [Store.size,az]
  · exact fun i hi => hb.other _ fun _ _ hx => nodup_ne_of_mem_lr nd hi (node_mem hx) rfl
  · intro i hi gt
    exact dllAt_of_lookup_eq_on (dl i hi) fun x hx =>
      hb.other _ fun j hj hy => level_ne nd (by omega : i ≠ j) hx hy rfl
