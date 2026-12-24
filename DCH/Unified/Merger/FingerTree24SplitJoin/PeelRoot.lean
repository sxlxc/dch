module

public import DCH.Unified.Merger.FingerTree24SplitJoin.RootParts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def peelRoot (side : Bool) : Step R 10 :=
  .seq (.copy rRoot reg4) (.seq (readRim side) (.ifEq reg6 rNull releaseRoot (detachPiece side)))

variable {h : ℕ} {v : NTree (h+1)} {a f : Rows} {g : Reg}

theorem peelRoot_exec (side : Bool) (o : (Band.tree h v).Owned a)
    (df : a.Disjoint f) (gr : g rRoot = .ptr v.rootAddr) :
    ∃ (e : RootParts side v) (b : Rows) (u : Reg),
      (peelRoot side).exec ⟨g,a ∪ f⟩ = some ⟨u,b ∪ f⟩ ∧ b.Disjoint f ∧
      Band.Replaces (Band.tree h v) e.band a b ∧
      u rRoot = .ptr e.leftAddr ∧ u rKey = .ptr e.rightAddr ∧
      u rItem = .ptr e.sep.addr ∧ u rNull = .nil ∧ (u reg6 = .nil ↔ e.height = h) := by

  obtain ⟨⟨row,hl,_,_,_,_,_,i0,i1,i2⟩,_⟩ := o.stored.1
  let z := Function.update g reg4 (g rRoot)
  obtain ⟨w,rd,rt,it,test,gn⟩ := readRim_exec (g := z) (side := side) (f := f) o.stored.1 hl gr
  have root : w rRoot = .ptr v.rootAddr := rt.trans gr
  have lo := v.hlo
  have hi := v.hhi
  have len := v.hlen
  by_cases thin : v.items.length = 1
  · obtain ⟨m,its⟩ := List.length_eq_one_iff.mp thin
    obtain ⟨l,r,cs⟩ := List.length_eq_two.mp (by omega : v.children.length = 2)
    have shape : v = fork v.addr l m r := by
      cases v; dsimp only at its cs; subst_vars; rfl
    have cr : v.credit = 1 + (l.credit + r.credit) := by
      rw [shape]; simp [NTree.credit,fork,degreeCredit]
    have ord : v.inOrder = sequenceOf l m r := by rw [shape]; simp [NTree.inOrder,fork,sequenceOf,interleave]
    have eq : w reg6 = .nil := by simp [test,i1,its,optPtr]
    have mid : w rItem = .ptr m.addr := by simp [it,outerSlot,i2,i1,i0,its,optPtr]
    obtain ⟨b,u,ex,d,rep,gl,gm,gk,nil,_⟩ := releaseOpen_exec (g := w) (p := v.addr) (l := l) (r := r)
      (m := m) (by rw [← shape]; exact o.nd) (by rw [← shape]; exact o.keys)
      (by rw [← shape]; exact o.stored.1) df root
    rw [← shape] at rep
    have run := Step.exec_seq (Step.exec_copy rRoot reg4 (⟨g,a ∪ f⟩ : Store24))
      (Step.exec_seq rd (Step.exec_ifEq_true (b := detachPiece side) (x := reg6) (y := rNull)
        (eq.trans gn.symm) ex))
    have nil6 : u reg6 = .nil := (saves_reg (i := reg6) (by decide) ex).trans eq
    cases side
    · exact ⟨⟨h,r,l,m,ord,.inl rfl,by omega,by simp [its]⟩,b,u,run,d,rep,gl,gk,gm.trans mid,nil,
        iff_of_true nil6 rfl⟩
    · exact ⟨⟨h,l,r,m,ord,.inl rfl,by omega,by simp [its]⟩,b,u,run,d,rep,gl,gk,gm.trans mid,nil,
        iff_of_true nil6 rfl⟩
  obtain ⟨x,xs,its,n⟩ := peel_slot side v.items lo
  obtain ⟨c,cs,kids,nc⟩ := peel_slot side v.children (by omega)
  let rest : NTree (h+1) := ⟨v.addr,xs,cs,by omega,by omega,by omega⟩
  let e : EdgeGap side h (h+1) := ⟨.top,v,rest,c,x,rfl,its,kids,by cases side <;> rfl⟩
  have ne : row item1Field ≠ .nil := by
    rw [i1,List.getElem?_eq_getElem (by omega : 1 < v.items.length)]; simp [optPtr]
  have mid : w rItem = .ptr x.addr := by
    rw [it]
    simpa only [outerSlot,flankField,ne,↓reduceIte] using
      flank_addr (v := v) its (by omega) i0 i1 i2
  obtain ⟨b,u,ex,op,gl,gm,gk,nil⟩ := e.expose o.stored.1 o.nd o.keys df root mid
  have neq : w reg6 ≠ w rNull := by rwa [test,gn]
  let out : RootParts side v := ⟨h+1,rest,c,x,e.order,.inr ⟨rfl,by change xs.length < _; omega⟩,e.credit,
    by cases side <;> simp [its]⟩
  have keep : saves reg6 (detachPiece side) = true := by cases side <;> decide
  have nz : u reg6 ≠ .nil := fun ez => ne (test.symm.trans ((saves_reg keep ex).symm.trans ez))
  have rep := e.exposed_parts op o.stored.2
  refine ⟨out,b,u,Step.exec_seq (Step.exec_copy _ _ _) (Step.exec_seq rd (Step.exec_ifEq_false neq ex)),
    op.disj,?_,?_,?_,gm,nil,iff_of_false nz (Nat.succ_ne_self _)⟩
  · cases side <;> exact rep
  · cases side <;> exact gl
  · cases side <;> exact gk
