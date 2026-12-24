module

public import DCH.Merger.Machine.RemovalPrimary
import Mathlib.Tactic

/-! The shared-coordinate exit preserves historical marks and all source
records without traversing the new hull. Its geometric justification
uses both shrinking and continued ownership of the old coordinate. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

variable {d : Bool} {s m u v n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
variable (st : Transition d s m u v n I dir l r A B es pre old post xs ids pkt)
include st

theorem Transition.publish (privacy : ∀ z∈xs,z.base∉[dir,l,r])
    (other : n.regs 7=ptr ((Retained.opposite d A B old).map Cell.base)) :
    ∃ res : CallResult SharedExit.program.machine.State, SharedExit.program.evaluates ⟨SharedExit.start,n.regs,n.heap⟩ res ∧
      res.output=(st.model.next.visible.filter (fun p => decide (p∉I.visible))).map st.model.loc ∧
      Indexed (Native.memory res.state) st.model.next dir l r st.model.A' st.model.B' st.model.loc ∧
      res.state.heap.keys=n.heap.keys ∧ (∀ i,FingerTree.Code.read res.state.heap i 0=FingerTree.Code.read n.heap i 0) ∧
      res.time≤60*(st.model.A'.length+st.model.B'.length)+18*st.model.next.visible.length+41 ∧
      res.peak≤n.heap.keys.card+res.output.length ∧ ((Retained.opposite d A B old).isSome → res.time≤1) := by
  have staged := st.staged privacy
  cases opp : Retained.opposite d A B old with
  | none =>
    have stop : n.regs 7=n.regs 2 := by simpa [opp,ptr,st.clear] using other
    have walk : FingerTree.Code.Flow.Trace SharedExit.program.machine ⟨SharedExit.start,n.regs,n.heap⟩
        (Link.liftState SharedExit.code SharedExit.scanAt (⟨finishStart,n.regs,n.heap⟩ : finishProgram.machine.State)) 1 n.heap.keys.card := by
      simpa only [stop,ite_true,Link.liftState] using SharedExit.step n
    obtain ⟨z,go,out,ix,keys,base,tm,peak⟩ := staged.publish st.clear
    obtain ⟨res,call,ro,rr,rh,rt,rp⟩ := Branch.continueCall (ca:=finishStart) (la:=finishStart) (ra:=finishStart)
      (cb:=SharedExit.start) (lb:=SharedExit.start) (rb:=SharedExit.start) SharedExit.scanAt SharedExit.scan_code walk go
    have eq : Native.memory res.state=Native.memory z.state := congrArg₂ Memory.mk rr rh
    exact ⟨res,call,ro.trans out,eq ▸ ix,rh ▸ keys,rh ▸ base,by omega,by rw [ro];omega,by simp⟩
  | some y =>
    have present : old.point∈st.model.next.points := by
      have found : y∈cells (!d) A B := List.mem_of_find?_eq_some opp
      have pt : y.point=old.point := of_decide_eq_true (List.find?_some (p:=fun z : Cell => decide (z.point=old.point)) opp)
      have mem := Retained.side_in (st.model.cellSide (!d) ▸ (st.model.unchanged ▸ found))
      have src : old.point∈(st.model.A'++st.model.B').map Cell.point := pt ▸ List.mem_map_of_mem (f:=Cell.point) mem
      simpa only [List.map_append,staged.left,staged.right,List.mem_append,Inputs.points,Finset.mem_union,List.mem_toFinset] using src
    obtain ⟨_,vis,report⟩ := st.model.legal.retained_coordinate present
    have surviving : n.regs 7≠.nil := by simp [other,opp,ptr]
    obtain ⟨res,ev,reg,heap,output,tm,peak⟩ := SharedExit.empty n st.clear surviving
    have eq : Native.memory res.state=n := congrArg₂ Memory.mk reg heap
    have ix := st.model.model (after:=n) privacy staged.roots staged.directory (fun p hp => by
      rw [show st.model.next.visible=I.visible from vis]; exact st.refs hp)
    exact ⟨res,ev,by change res.output=(I.report st.model.next).map _;simp [output,show I.report st.model.next=[] from report],
      eq ▸ ix,heap ▸ rfl,heap ▸ fun _ => rfl,by omega,by simp [output,peak],fun _ => tm⟩

end DCH.Merger.Physical.TwoSource
