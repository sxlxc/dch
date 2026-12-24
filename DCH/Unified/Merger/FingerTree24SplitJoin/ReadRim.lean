module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Rim
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def outerSlot (side : Bool) (r : Record) : Word :=
  if side then (if r item2Field = .nil then
    (if r item1Field = .nil then r item0Field else r item1Field) else r item2Field)
  else r item0Field

def readRim (side : Bool) : Step R 10 :=
  .seq (Step.seqList [.clear rNull,.read reg4 parentField reg5,.read reg5 item0Field rItem,
    .read reg5 item1Field reg6,.read reg5 item2Field reg7])
    (if side then .ifEq reg7 rNull (.ifEq reg6 rNull .skip (.copy reg6 rItem)) (.copy reg7 rItem)
    else .skip)

variable {h H : ℕ} {side : Bool} {g : Reg} {a f : Rows}

theorem readRim_exec {p : NTree h} {addr : ℕ} {row : Record}
    (pc : p.NodesStored a addr) (hl : a.lookup addr = some row)
    (gp : g reg4 = .ptr p.rootAddr) :
    ∃ u, (readRim side).exec ⟨g,a ∪ f⟩ = some ⟨u,a ∪ f⟩ ∧
      u rRoot = g rRoot ∧ u rItem = outerSlot side row ∧ u reg6 = row item1Field ∧ u rNull = .nil := by
  obtain ⟨r,hr,hp,_⟩ := p.node_row_stored pc
  let z := Function.update g rNull Word.nil
  let u := Function.update z reg5 (r parentField)
  let v := Function.update u rItem (row item0Field)
  let w := Function.update v reg6 (row item1Field)
  let t := Function.update w reg7 (row item2Field)
  have a1 := Step.exec_read reg4 parentField reg5 (s := ⟨z,a ∪ f⟩) gp (lookup_union_owned hr)
  have a2 := Step.exec_read reg5 item0Field rItem (s := ⟨u,a ∪ f⟩) hp (lookup_union_owned hl)
  have a3 := Step.exec_read reg5 item1Field reg6 (s := ⟨v,a ∪ f⟩) hp (lookup_union_owned hl)
  have a4 := Step.exec_read reg5 item2Field reg7 (s := ⟨w,a ∪ f⟩) hp (lookup_union_owned hl)
  have rd := Step.exec_seq (Step.exec_clear rNull (⟨g,a ∪ f⟩ : Store24)) (Step.exec_seq a1
    (Step.exec_seq a2 (Step.exec_seq a3 a4)))
  cases side
  · exact ⟨t,Step.exec_seq rd rfl,rfl,rfl,rfl,rfl⟩
  by_cases e : row item2Field = .nil
  · have te : t reg7 = t rNull := e
    by_cases d : row item1Field = .nil
    · have td : t reg6 = t rNull := d
      exact ⟨t,Step.exec_seq rd (Step.exec_ifEq_true te (Step.exec_ifEq_true td rfl)),rfl,
        by simp [outerSlot,e,d]; rfl,rfl,rfl⟩
    · have td : t reg6 ≠ t rNull := d
      exact ⟨_,Step.exec_seq rd (Step.exec_ifEq_true te (Step.exec_ifEq_false td rfl)),rfl,
        by simp [outerSlot,e,d]; rfl,rfl,rfl⟩
  · have te : t reg7 ≠ t rNull := e
    exact ⟨_,Step.exec_seq rd (Step.exec_ifEq_false te rfl),rfl,by simp [outerSlot,e]; rfl,rfl,rfl⟩

theorem EdgeGap.rim (w : EdgeGap side h H) (ns : w.tree.NodesStored a w.tree.rootAddr) :
    w.piece.NodesStored a w.old.addr ∧ ∃ row, a.lookup w.old.addr = some row ∧
      outerSlot side row = .ptr w.sep.addr ∧ row item1Field ≠ .nil := by
  obtain ⟨⟨row,hl,_,_,_,_,_,i0,i1,i2⟩,_,cs⟩ := (w.stored ns).2
  have ne : row item1Field ≠ .nil := by
    have lt : 1 < w.old.items.length := by
      have := w.rest.hlo
      rw [w.its]; split <;> simp <;> omega
    rw [i1,List.getElem?_eq_getElem lt]; simp [optPtr]
  refine ⟨cs _ (by rw [w.cs]; split <;> simp),row,hl,?_,ne⟩
  have eq := flank_addr (v := w.old) w.its w.arity i0 i1 i2
  simpa only [outerSlot,flankField,ne,↓reduceIte] using (show flankField side row = .ptr w.sep.addr from eq)

theorem BinaryEdge.rim (b : BinaryEdge side h H) (ns : b.tree.NodesStored a b.tree.rootAddr) :
    b.piece.NodesStored a b.host ∧ ∃ row, a.lookup b.host = some row ∧
      outerSlot side row = .ptr b.sep.addr ∧ row item1Field = .nil := by
  have pc := (b.stored ns).2.2.1
  rw [BinaryEdge.tree,b.ctx.plug_rootAddr,NPath.NodesStored_plug] at ns
  obtain ⟨_,⟨⟨r,hl,_,_,_,_,_,i0,i1,i2⟩,_⟩⟩ := ns
  refine ⟨pc,r,?_,?_,?_⟩ <;> cases side <;>
    simp [BinaryEdge.node,fork,optPtr,outerSlot] at * <;> simp_all
