module

public import DCH.Hull.ChartSlotGroveIndexWrite
import Mathlib.Tactic

/-! Only the newly cloned interval needs indexing. Both source order and exact register costs are checked on the caller's heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

namespace Write
open Merger.Physical.BridgeCode (assign)
variable {a b c₀ : LocalStore}
theorem markAll_runs (arg : At a (nextAt (ids X) .nil) (nextAt (ids Y) hi))
    (left : Links a.heap 1 (ids X) .nil) (right : Links a.heap 1 (ids Y) hi)
    (nd : (ids X).Nodup) (same : X.map Merger.Physical.Cell.point=Y.map Merger.Physical.Cell.point) :
    ∃b,markAll.Runs a b (11*X.length+1) a.size ∧ Hold a b ∧
      Changes a.heap b.heap X ∧ Aligned b.heap X Y := by
  induction X generalizing Y a with
  | nil =>
    have halt : loopGuard.target a=some false := by
      rw [loopGuard,Comparison.target,arg.2.2.1,arg.2.2.2];rfl
    exact ⟨a,Routine.while_done halt,⟨rfl,rfl,rfl⟩,⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩,
      by simp [Aligned]⟩
  | cons x X ih =>
    cases Y with
    | nil => simp at same
    | cons y Y =>
      have active : loopGuard.target a=some true := by
        rw [loopGuard,Comparison.target,arg.2.2.1,arg.2.2.2];rfl
      obtain ⟨pt,tail⟩ := List.cons.inj same
      obtain ⟨u,one,hold,at_,early,link⟩ :=
        markOne_runs (x:=x) (y:=y) arg left.1 right.1
      obtain ⟨off,unique⟩ := List.nodup_cons.mp nd
      obtain ⟨b,rest,fix,later,written⟩ := ih at_
        (left.2.copy fun _ _ => early.field _ _ (by decide))
        (right.2.copy fun _ _ => early.field _ _ (by decide)) unique tail
      have size : u.size=a.size := congrArg Finset.card early.keys
      refine ⟨b,(Routine.while_step (reg:=0) active one rest).mono (by simp;omega) (by omega),
        ⟨fix.1.trans hold.1,fix.2.1.trans hold.2.1,fix.2.2.trans hold.2.2⟩,early.cons later,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|after_
      · refine ⟨y,List.mem_cons_self,pt.symm,?_⟩
        unfold Wire.word FingerTree.Code.read
        rw [later.other _ off]
        exact link
      obtain ⟨q,hq,data⟩ := written _ after_
      exact ⟨q,.tail _ hq,data⟩

theorem bind_runs (src : a.reg 1=head X) (dst : a.reg 8=nextAt (ids Y) hi)
    (left : Links a.heap 1 (ids X) .nil) (right : Links a.heap 1 (ids Y) hi)
    (nd : (ids X).Nodup) (same : X.map Merger.Physical.Cell.point=Y.map Merger.Physical.Cell.point) :
    ∃b,bind.Runs a b (11*X.length+9) a.size ∧ Hold a b ∧
      Changes a.heap b.heap X ∧ Aligned b.heap X Y := by
  let m := (a.put 2 (head X)).put 3 .nil
  let n := m.put 4 (Wire.gateBit (head X))
  have start : (ops [.assignment (.copy 1 2),.assignment (.clear 3)]).exec a=some m := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,src,m]
  have ev : init.exec a=some n := by
    rw [init,Script.exec,start];exact flag_exec (a:=m) rfl
  have first : nextAt (ids X) .nil=head X := by cases X <;> rfl
  have marked_ : At n (nextAt (ids X) .nil) (nextAt (ids Y) hi) := by
    rw [first];exact ⟨rfl,dst,rfl,rfl⟩
  obtain ⟨b,go,fixed,edit,links⟩ := markAll_runs marked_ left right nd same
  have begin_ := (init.sound 0 ev).1
  exact ⟨b,(Routine.seq_runs 0 begin_ go).mono (by rw [show init.cost=7 from rfl];omega)
    (max_le le_rfl begin_.output_size),fixed,edit,links⟩

theorem growing : RecordFields.Growing bind :=
  (RecordFields.script_effect true _ _).seq ((RecordFields.script_effect true _ _).loop _ _) _

theorem forward (chain : Merger.Physical.Chain H 1 X) :
    Links H 1 (ids X) .nil := by
  induction X with
  | nil => trivial
  | cons x X ih =>
    refine ⟨?_,ih chain.tail⟩
    obtain ⟨row,lk,_,toNext,_⟩ := chain
    exact Option.map_eq_some_iff.mpr ⟨row,lk,by cases X <;> exact toNext⟩

theorem Changes.chain (edit : Changes H K X) (before : Merger.Physical.Chain H 1 Y) :
    Merger.Physical.Chain K 1 Y := by
  refine build_chain _ ((forward before).copy (fun _ _ => edit.field _ _ (by decide))) ?_
  intro y hy
  obtain ⟨line,base⟩ := Merger.Physical.SourceSplice.Chain.hasPayload before hy
  exact ⟨(edit.field _ _ (by decide)).trans line,
    base_copy base fun _ hf => edit.field _ _ (by omega)⟩

end Write

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
