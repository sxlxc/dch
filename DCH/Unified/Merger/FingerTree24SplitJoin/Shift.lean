module

public import DCH.Unified.Merger.FingerTree24SplitJoin.EdgeGap
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def readHost : Step R 10 := Step.seqList [
  .read reg5 child0Field reg10, .read reg5 child1Field reg11,
  .read reg5 child2Field reg12, .read reg5 child3Field reg13,
  .read reg5 item0Field reg15, .read reg5 item1Field reg16, .read reg5 item2Field reg17]

def shiftHost (side : Bool) : Step R 10 :=
  if side then
    .ifEq reg17 rNull (Step.seqList [.copy reg12 reg7,.clear reg12,.clear reg16]) (.copy reg13 reg7)
  else Step.seqList [.copy reg10 reg7,.copy reg11 reg10,.copy reg12 reg11,.copy reg13 reg12,
    .copy reg16 reg15,.copy reg17 reg16]

namespace EdgeGap
variable {h H : ℕ} {side : Bool} {g : Reg} {a f : Rows} (e : EdgeGap side h H)

structure Loaded (g : Reg) : Prop where
  root : g rRoot = .ptr e.tree.rootAddr
  item : g rItem = .ptr e.sep.addr
  node : g reg5 = .ptr e.rest.addr
  null : g rNull = .nil
  piece : g reg7 = .ptr e.piece.rootAddr
  c0 : g reg10 = optPtr (e.rest.children[0]?.map NTree.rootAddr)
  c1 : g reg11 = optPtr (e.rest.children[1]?.map NTree.rootAddr)
  c2 : g reg12 = optPtr (e.rest.children[2]?.map NTree.rootAddr)
  i0 : g reg15 = optPtr (e.rest.items[0]?.map Item.addr)
  i1 : g reg16 = optPtr (e.rest.items[1]?.map Item.addr)

theorem arity : e.rest.items.length = 1 ∨ e.rest.items.length = 2 := by
  have hi := e.old.hhi
  have lo := e.rest.hlo
  rw [e.its] at hi
  split at hi <;> simp at hi <;> omega

theorem load (st : e.old.NodesStored a (e.ctx.parentOf e.old.rootAddr))
    (root : g rRoot = .ptr e.tree.rootAddr) (item : g rItem = .ptr e.sep.addr)
    (node : g reg5 = .ptr e.old.addr) (gn : g rNull = .nil) :
    ∃ g', (Step.seq readHost (shiftHost side)).exec ⟨g,a ∪ f⟩ = some ⟨g',a ∪ f⟩ ∧ e.Loaded g' := by
  obtain ⟨⟨row,hl,_,c0,c1,c2,c3,i0,i1,i2⟩,_⟩ := st
  have rd := readPar7_exec (frame := f) node hl
  have ar := e.arity
  have len := e.rest.hlen
  rw [e.addr] at node
  cases side
  · simp only [e.cs,e.its,Bool.false_eq_true,↓reduceIte,List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.map_some,optPtr] at c0 c1 c2 c3 i0 i1 i2
    refine ⟨_,Step.exec_seq rd (show (shiftHost false).exec _ = some _ from rfl),?_⟩
    exact ⟨root,item,node,gn,c0,c1,c2,c3,i1,i2⟩
  · simp only [e.cs,e.its,↓reduceIte] at c0 c1 c2 c3 i0 i1 i2
    rcases ar with one|two
    · obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp one
      obtain ⟨u,v,hc⟩ := List.length_eq_two.mp (by omega : e.rest.children.length = 2)
      simp [hx,hc,optPtr] at c0 c1 c2 i0 i1 i2
      have test : row item2Field = g rNull := i2.trans gn.symm
      refine ⟨_,Step.exec_seq rd (show (shiftHost true).exec _ = some _ from
        Step.exec_ifEq_true (x := reg17) (y := rNull) test rfl),?_⟩
      constructor
      · exact root
      · exact item
      · exact node
      · exact gn
      · exact c2
      · rw [hc]; exact c0
      · rw [hc]; exact c1
      · rw [hc]; rfl
      · rw [hx]; exact i0
      · rw [hx]; rfl
    · obtain ⟨x,y,hx⟩ := List.length_eq_two.mp two
      obtain ⟨u,v,w,hc⟩ := List.length_eq_three.mp (by omega : e.rest.children.length = 3)
      simp [hx,hc,optPtr] at c0 c1 c2 c3 i0 i1 i2
      have test : row item2Field ≠ g rNull := by rw [gn,i2]; simp
      refine ⟨_,Step.exec_seq rd (show (shiftHost true).exec _ = some _ from
        Step.exec_ifEq_false (x := reg17) (y := rNull) test rfl),?_⟩
      constructor
      · exact root
      · exact item
      · exact node
      · exact gn
      · exact c3
      · rw [hc]; exact c0
      · rw [hc]; exact c1
      · rw [hc]; exact c2
      · rw [hx]; exact i0
      · rw [hx]; exact i1
end EdgeGap
