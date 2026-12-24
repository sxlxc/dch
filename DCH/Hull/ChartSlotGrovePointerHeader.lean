module

public import DCH.Hull.ChartSlotGrovePointerLoop
import Mathlib.Tactic

/-! Reconstruct predecessor, successor and incoming-bridge fields directly from published occurrence locators. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

def threadHandles : Routine R F := .seq 5 (enterStitch.code 5) (.seq 5 linkLoop (footStep.code 5))

theorem threadHandles_runs {s : Mem} (ns : Pointers s.heap (s.reg 2) ids xs)
    (lv : ∀a∈xs,a∈s.heap.keys) (apart : ids.Disjoint xs)
    (lo : s.reg 1=.nil) (hi : s.reg 3=.nil) (nil_ : s.reg 5=.nil) (zero : s.reg 19=.scalar 0) :
    ∃u,threadHandles.Runs s u (sewCost xs.length) s.size ∧
      u.heap=applyEdits s.heap (stitch none none xs) ∧ u.reg 2=s.reg 2 := by
  let b := ((s.put 33 (s.reg 1)).put 0 (s.reg 2)).put 1 .nil
  let t := b.put 18 (.scalar (if s.reg 2=.nil then 0 else 1))
  have warm : enterStitch.exec s=some t := by
    simp only [enterStitch,Script.exec,assign,Atom.exec,Assignment.eval,Option.bind_some]
    exact checked b
  have flag : collecting t := by simp [collecting,t,b,Store.put,Function.update]
  obtain ⟨v,loop,close,head_⟩ := link_loop (s:=t) (left:=none) ns lv apart lo hi rfl nil_ zero flag
  have ⟨w,sz⟩ := enterStitch.sound 5 warm
  have ⟨last,sv⟩ := footStep.sound 5 close
  have pair := Routine.seq_runs 5 loop last
  have out := Routine.seq_runs 5 w pair
  let u : Mem := {v with heap:=applyEdits s.heap (stitch none none xs)}
  have baseSize : v.size ≤ s.size := loop.output_size
  exact ⟨u,out.mono le_rfl (by rw [sz];omega),rfl,head_⟩

def readFirst : Code := .seq (assign (.clear 5)) <| .seq (assign (.clear 33)) <| .seq (assign (.clear 1)) <|
  .seq (set 19 0) <| .seq (.branch (.equal 2 5) (assign (.clear 0)) (load 2 3 0)) checkEnd

def placeIncoming : Routine R F := .seq 5 (readFirst.code 5) markLoop

theorem placeIncoming_runs {I loc s} {ids} (inc : Membership s.heap I loc) (chain : Doubly s.heap (I.visible.map loc))
    (packet : Pointers s.heap (s.reg 2) ids (I.visible.map loc)) (unique : (I.visible.map loc).Nodup)
    (live : ∀ q∈I.visible,loc q∈s.heap.keys) :
    ∃ u,placeIncoming.Runs s u (readFirst.cost+1+markCost I.visible.length) s.size ∧
      u.heap=applyEdits s.heap (marks I loc none I.visible) ∧ Incoming u.heap I loc ∧
      Doubly u.heap (I.visible.map loc) ∧ u.reg 2=s.reg 2 := by
  let m := (((s.put 5 .nil).put 33 .nil).put 1 .nil).put 19 (.scalar 0)
  let b := m.put 0 (Publish.encode loc I.visible.head?)
  let t := b.put 18 (.scalar (if b.reg 0=b.reg 1 then 0 else 1))
  have grab : (Script.branch (.equal 2 5) (assign (.clear 0)) (load 2 3 0)).exec m=some b := by
    generalize at_ : s.reg 2=w at packet
    cases shape : I.visible with
    | nil =>
      rw [shape,List.map_nil] at packet
      cases packet
      simp [b,m,at_,shape,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,Publish.encode,Store.put,Function.update]
    | cons q qs =>
      rw [shape,List.map_cons] at packet
      cases packet with
      | @cons i _ w ns _ data _ _ =>
        have ptr : m.reg 2=.ptr i := at_
        have read_ : read m.heap i 3=some (.ptr (loc q)) := data
        simp [Script.exec,Comparison.target,ptr,show m.reg 5=.nil from rfl,read_exec (d:=0) ptr read_,b,shape,Publish.encode]
  have warm : readFirst.exec s=some t := by
    change (((Script.branch (.equal 2 5) (assign (.clear 0)) (load 2 3 0)).exec m).bind checkEnd.exec)=some t
    rw [grab];exact checked b
  obtain ⟨u,run,heap,kept⟩ := mark_loop (s:=t) inc (List.Subset.refl _) (prev:=none) (by simp) live chain.forward rfl rfl rfl rfl rfl
    (by simp [collecting,t,b,Store.put,Function.update])
  have ⟨begin_,sz⟩ := readFirst.sound 5 warm
  have final : u.heap=applyEdits s.heap (marks I loc none I.visible) := heap
  have same (a) (f : Fin 9) (ne : f≠5) : read u.heap a f=read s.heap a f := by rw [final];exact mark_frame _ _ _ _ _ _ _ (.inr ne)
  exact ⟨u,by simpa [placeIncoming,sz] using Routine.seq_runs 5 begin_ run,final,final ▸ marks_incoming unique live,
    ⟨chain.forward.copy (fun a _ => same a 6 (by decide)),chain.backward.copy (fun a _ => same a 1 (by decide))⟩,kept⟩



end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
