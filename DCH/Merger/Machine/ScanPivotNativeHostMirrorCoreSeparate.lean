module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreFreshRoot
public import DCH.Merger.Machine.ScanPivotNativeCreate
import Mathlib.Tactic

/-! Expose the fresh directory in the ten-register creation trace together with the public output packet and caller frame. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Init

theorem separate_stage (legal : I.Legal)
    (lhs : s.reg 0=head A) (rhs : s.reg 1=head B) (a : Chain s.heap 1 A) (b : Chain s.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    ∃t m dir l r es ids,PaperReplace.buildSources.Runs s t (112*(A.length+B.length)+94)
      (s.size+2*(A.length+B.length)+3) ∧ Initial s m I dir l r A B es ∧
      (∀d,headers l r d≠dir) ∧
      t.reg 9=.ptr dir ∧ Allocated m.heap t.heap ids ∧
      Nodes SharedHandle.Creation.program t.heap (t.reg 2) ids (I.visible.map (locate es)) := by
  obtain ⟨res,ev,dir,l,r,es,state,vals,work,peak,space,keys,fresh,frame,hidden⟩ :=
    run_framed_clean ⟨s.reg,s.heap⟩ I legal A B lhs rhs a b nd pa pb
  have apart := directory_apart ⟨s.reg,s.heap⟩ I legal A B lhs rhs a b nd pa pb ev state
  obtain ⟨last,call,⟨ids,nodes,unique,heap⟩,time,size⟩ := ev
  let t : Local := ⟨last.reg,last.heap⟩
  have al : Allocated res.state.heap last.heap ids := by rw [heap];exact raw_allocated nodes unique
  have run : PaperReplace.buildSources.Runs s t call.time call.space :=
    ⟨last.pc,call.halted,Branch.trace_call call⟩
  have root := state.roots.current
  rw [heap] at root
  rw [vals] at nodes
  exact ⟨t,_,dir,l,r,es,ids,run.mono (time ▸ work) (size ▸ peak),
    ⟨state,hidden,frame,fresh,keys,space⟩,apart,root,al,nodes⟩

theorem create_distinct (legal : I.Legal)
    (lhs : s.reg 0=head A) (rhs : s.reg 1=head B) (a : Chain s.heap 1 A) (b : Chain s.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right)
    (bases : BasesFrom D A B) :
    ∃t m dir l r es out,create.Runs s t (createCost (A.length+B.length) I.visible.length)
      (s.size+2*(A.length+B.length)+3) ∧
      (∀d,headers l r d≠dir) ∧ Created D s t m I dir l r A B es out := by
  obtain ⟨v,w,dir,l,r,es,ids,run,raw,apart,root,allocation,packet⟩ :=
    separate_stage legal lhs rhs a b nd pa pb
  have mem (q) (hq : q∈I.visible) := points_of_ready raw.ready (upperVertices_subset _ (mem_upperChain.mp hq))
  have distinct : I.visible.Nodup := (upperChain_increasing I.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  have unique := distinct.map_on (f:=locate es) fun x hx y hy => raw.ready.indexed.uniqueHandle _ (mem x hx) _ (mem y hy)
  have live (q) (hq : q∈I.visible) : locate es q∈w.heap.keys :=
    Retained.read_live (raw.ready.indexed.refs _ (mem _ hq)).2.2.1
  obtain ⟨u,step,allocated,rows,dbl,inc,mark⟩ :=
    boot_runs I (locate es) v w.heap allocation packet (ready_members raw.ready) unique live
  let m : Memory := ⟨w.regs,publicFields w.heap I (locate es)⟩
  have init : Initial s m I dir l r A B es := raw.published mark
  have merger : Stored D dir l r A B I (locate es) m.heap :=
    ⟨⟨⟨m.regs,init.ready.indexed⟩,bases,dbl,inc⟩,init.clean⟩
  have removed : ∀i,m.heap.lookup i=if i∈ids then none else u.heap.lookup i := by
    intro i
    rw [←MergerOutput.erased_lookup,allocated.erase]
  obtain ⟨t,cells,adapter,ext,keys,out,chain,names,data,addr⟩ :=
    MergerOutput.adapter_runs u m.heap D I.visible (locate es) ids rows allocated.nodup removed
      (fun _ h => merger.1.point h)
  refine ⟨t,m,dir,l,r,es,cells,(Routine.seq_runs 0 run (Routine.seq_runs 0 step adapter)).mono
      le_rfl (max_le le_rfl (max_le run.output_size (step.output_size.trans run.output_size))),
    apart,init,merger,ext,(adapter_root adapter).trans ((preserves step).trans root),out,chain,names,data,?_,?_⟩
  · rw [addr];exact new_cells allocated
  · have len : ids.length=I.visible.length := by simp [←addr,←names]
    rw [Store.size,keys,allocated.size,len]

end Init

end Compact


end DCH.JoinDelete.Physical.ForkPath.Borrowed
