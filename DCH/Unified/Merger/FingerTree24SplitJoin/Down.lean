module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Match
public import DCH.Unified.Merger.FingerTree24SplitJoin.EdgeGap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

/-- On the left boundary follow the last child. On the right boundary
follow the first child. At the bottom both reads give nil. -/
def downStep (side : Bool) : Step R 10 :=
  if side then .read reg5 child0Field reg8 else readLastChildStep reg5 reg8

def face (side : Bool) (xs : List ℕ) := if side then xs.head? else xs.getLast?

variable {side : Bool} {p d : ℕ} {a f : Rows} {g : Reg}

theorem down_nil {t : NTree 0} (ns : t.NodesStored a p)
    (cur : g reg5 = .ptr t.rootAddr) (gn : g rNull = .nil) :
    (downStep side).exec ⟨g,a ∪ f⟩ = some ⟨Function.update g reg8 .nil,a ∪ f⟩ := by
  obtain ⟨⟨r,hl,_,c0,c1,c2,c3,_⟩,_⟩ := ns
  have look := lookup_union_owned (frame := f) hl
  change g reg5 = .ptr t.addr at cur
  cases side
  · let u := Function.update g reg8 Word.nil
    have r3 := Step.exec_read reg5 child3Field reg8 (s := ⟨g,a ∪ f⟩) cur look
    have r2 := Step.exec_read reg5 child2Field reg8 (s := ⟨u,a ∪ f⟩) cur look
    have r1 := Step.exec_read reg5 child1Field reg8 (s := ⟨u,a ∪ f⟩) cur look
    rw [c3] at r3
    rw [c2] at r2
    rw [c1] at r1
    have e : u reg8 = u rNull := gn.symm
    have same : (⟨u,a ∪ f⟩ : Store24).put reg8 (.nil) = ⟨u,a ∪ f⟩ := by
      simp [u,Store.put]
    rw [same] at r1 r2
    exact Step.exec_seq r3 (Step.exec_ifEq_true e (Step.exec_seq r2 (Step.exec_ifEq_true e r1)))
  · have rd := Step.exec_read reg5 child0Field reg8 (s := ⟨g,a ∪ f⟩) cur look
    rw [c0] at rd
    exact rd

theorem down_child {t : NTree (d+1)} (ns : t.NodesStored a p)
    (cur : g reg5 = .ptr t.rootAddr) (gn : g rNull = .nil) :
    ∃ c : NTree d, (downStep side).exec ⟨g,a ∪ f⟩ =
      some ⟨Function.update g reg8 (.ptr c.rootAddr),a ∪ f⟩ ∧
      c.NodesStored a t.rootAddr ∧
      ∀ i ≤ d, face side (t.levelAt i) = face side (c.levelAt i) := by
  have ne : t.children ≠ [] := by intro e; have := t.hlen; simp [e] at this
  cases side
  · let c := t.children.getLast ne
    refine ⟨c,readLastChildStep_exec (u := t) (by decide) (by decide) cur gn ns,
      ns.2.2 _ (List.getLast_mem ne),?_⟩
    intro i hi
    have eq : t.levelAt i = t.children.dropLast.flatMap (NTree.levelAt i) ++ c.levelAt i := by
      rw [NTree.levelAt,ite_eq_right (by omega : i ≠ d+1)]
      conv => lhs; rw [← List.dropLast_append_getLast ne]
      simp [List.flatMap_append,c]
    rw [eq]
    simp [face,List.getLast?_append,List.getLast?_eq_getLast_of_ne_nil (c.levelAt_nonempty hi)]
  · obtain ⟨c,cs,hc⟩ := List.exists_cons_of_ne_nil ne
    obtain ⟨⟨r,hl,_,c0,_⟩,_,children⟩ := ns
    have rd := Step.exec_read reg5 child0Field reg8 (s := ⟨g,a ∪ f⟩) cur (lookup_union_owned hl)
    rw [c0,hc] at rd
    refine ⟨c,rd,children _ (by rw [hc]; simp),?_⟩
    intro i hi
    simp [face,NTree.levelAt,show i ≠ d+1 by omega,hc,List.head?_append,List.head?_eq_some_head (c.levelAt_nonempty hi)]
