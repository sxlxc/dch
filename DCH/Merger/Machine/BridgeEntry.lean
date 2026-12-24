module

public import DCH.Merger.Machine.BridgeRun
public import DCH.Merger.Machine.BridgeTape

/-! The event operation accepts its two facing shells and source header
pointers, computes the separating midpoint and opens both search windows
without traversing either chain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine FingerTree.Code SourceSplice
open scoped Classical

def setup : Code :=
  .seq (getX 0 30) <| .seq (getX 1 31) <|
  ops [.assignment (.arithmetic .add 30 31 4),.assignment (.copy 0 2),.assignment (.copy 1 3),
    .assignment (.clear 5),.assignment (.constant 1 6),.assignment (.constant 2 7),
    .assignment (.constant 3 8),.assignment (.constant 4 9),.assignment (.constant 1 18),
    .assignment (.constant 0 19),.read 16 1 20,.assignment (.copy 0 21),
    .assignment (.copy 1 22),.read 17 8 23]

structure Layout.Event {e : ExecutedSearch} (P : Layout e) (s : Mem) : Prop where
  left : s.reg 0=.ptr (P.l.cell e.start.left.atIndex).addr
  right : s.reg 1=.ptr (P.r.cell e.start.right.atIndex).addr
  leftGate : P.l.fence=.ptr (P.l.cell e.start.left.atIndex).addr
  rightGate : P.r.fence=.ptr (P.r.cell e.start.right.atIndex).addr
  leftTip : e.start.left.hi-1=e.start.left.atIndex
  rightTip : e.start.right.lo=e.start.right.atIndex
  leftEnd : ∃ h,s.reg 16=.ptr h ∧ read s.heap h 1=some (.ptr (P.l.cell e.start.left.lo).addr)
  rightEnd : ∃ h,s.reg 17=.ptr h ∧ read s.heap h 8=some (.ptr (P.r.cell (e.start.right.hi-1)).addr)
  divider : 2*e.z=(P.l.cell e.start.left.atIndex).point.1+(P.r.cell e.start.right.atIndex).point.1
  leftTables : ∀ f,s.reg (headReg false f)=firstArc (P.lt.arcs f)
  rightTables : ∀ f,s.reg (headReg true f)=firstArc (P.rt.arcs f)

theorem Layout.enter {e : ExecutedSearch} (P : Layout e) {s : Mem} (rows : P.Rows s.heap) (E : P.Event s) :
    ∃ u,setup.exec s=some u ∧ u.heap=s.heap ∧ P.At u e.start ∧ (Comparison.less 19 18).target u=some true := by
  have li := e.valid.1.2.trans_le e.valid.2.2.1
  have ri := e.valid.2.2.2.1.2.trans_le e.valid.2.2.2.2.2
  let l := P.l.cell e.start.left.atIndex
  let r := P.r.cell e.start.right.atIndex
  let a := (s.put 30 (.ptr l.base)).put 30 (.scalar l.point.1)
  let b := (a.put 31 (.ptr r.base)).put 31 (.scalar r.point.1)
  have left : (getX 0 30).exec s=some a := getX_exec (rows.left _ li).own E.left
  have right : (getX 1 31).exec a=some b := getX_exec (rows.right _ ri).own E.right
  obtain ⟨lh,lr,field⟩ := E.leftEnd
  obtain ⟨rh,rr,field'⟩ := E.rightEnd
  obtain ⟨L,look,entry⟩ := fetch field
  obtain ⟨R,look',entry'⟩ := fetch field'
  let m := ((((((((((b.put 4 (.scalar (l.point.1+r.point.1))).put 2 (s.reg 0)).put 3 (s.reg 1)).put 5 (Word.nil)).put 6 (.scalar 1)).put 7 (.scalar 2)).put 8 (.scalar 3)).put 9 (.scalar 4)).put 18 (.scalar 1)).put 19 (.scalar 0))
  let u := (((m.put 20 (L 1)).put 21 (s.reg 0)).put 22 (s.reg 1)).put 23 (R 8)
  refine ⟨u,?_,rfl,⟨?_,?_,?_⟩,?_⟩
  · simp only [setup,Script.exec,left,Option.bind_some,right]
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,u,m,b,a,Store.put,lr,rr,look,look',Function.update]
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [u,m,Store.put,Function.update,l,r,E.divider]
  · refine ⟨E.left,?_,?_,?_⟩
    · simpa [u,m,Store.put,gateReg,Function.update,E.leftGate] using E.left
    · intro f;cases f <;> simp [u,m,b,a,Store.put,Function.update,edgeReg,entry,E.leftTip,E.left]
    · intro f;cases f <;> exact E.leftTables _
  · refine ⟨E.right,?_,?_,?_⟩
    · simpa [u,m,Store.put,gateReg,Function.update,E.rightGate] using E.right
    · intro f;cases f <;> simp [u,m,b,a,Store.put,Function.update,edgeReg,entry',E.rightTip,E.right]
    · intro f;cases f <;> exact E.rightTables _
  · norm_num [Comparison.target,u,m,Store.put,Function.update]

def findBridge : Routine R F := .seq 5 (setup.code 5) walk

theorem Layout.findBridge_runs {e : ExecutedSearch} (P : Layout e) {s : Mem} (rows : P.Rows s.heap) (E : P.Event s) :
    ∃ u,findBridge.Runs s u (setup.cost+1+walkBudget (e.departed.length+1)) s.size ∧ u.heap=s.heap ∧
      P.At u e.result.final ∧ BridgeContacts e.U e.V (P.l.cell e.result.final.left.atIndex).point
        (P.r.cell e.result.final.right.atIndex).point
        (edgeSlope (P.l.cell e.result.final.left.atIndex).point (P.r.cell e.result.final.right.atIndex).point) := by
  obtain ⟨t,first,heap,at_,go⟩ := P.enter rows E
  have ⟨boot,size⟩ := setup.sound 5 first
  obtain ⟨u,next,h,ax,contact⟩ := P.search (heap ▸ rows) at_ go
  exact ⟨u,by simpa [findBridge,size] using Routine.seq_runs 5 boot next,h.trans heap,ax,contact⟩

end DCH.Merger.Physical.BridgeCode
