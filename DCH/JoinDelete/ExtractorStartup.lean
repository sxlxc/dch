module

public import DCH.JoinDelete.ExtractorNative
import Mathlib.Tactic

/-! Retain the inner Create receipt through the bridge initialization
and conversion to a public packet. The physical setup cost is measured
once, including the entire shared-heap prefix. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Startup
open SharedHandle.Creation ForkPath.Borrowed.Compact.Init
open BridgeCode
open Merger.Publish (Allocated)

variable {m : Memory} {out : List Cell}

/-- The same state and table are used by the parent, the native routine,
and the potential. The caller can remove the returned shells. -/
structure Initialized (D : Physical.Directory) (u t : Local) (I : Inputs)
    (dir l r : ℕ) (A B : List Cell) (ans : CallResult Cache) (loc : LocatorTable) : Prop where
  retained : ∃ m es out, Created D u t m I dir l r A B es out ∧ loc.locate=locate es
  cost : ans.time=creationFee (A.length+B.length) I.visible.length
  native : Init.create.Runs u t ans.time (u.size+2*(A.length+B.length)+3)
  peak : 2*(A.length+B.length)+3≤ans.peak
  executed : publicOps.create I.left I.right ans
  stored : Stored D dir l r A B I loc.locate t.heap
  pair : Paired D dir t.heap ans.state I loc
  fresh : ∀i∈[dir,l,r],i∉u.heap.keys
  frame : ∀i row,u.heap.lookup i=some row → i∉addresses A B → t.heap.lookup i=some row
  root : t.reg 9=.ptr dir
  packet : Transfer D t.heap I.visible (t.reg 0) loc (fun k => Paired D dir k ans.state I loc)
  ordered : ans.output=I.visible.map loc.locate
  decoded : ans.output.map (publicOps.read ans.state)=I.visible.map some
  time : ans.time+credit_ ans.state≤billed_*(1+I.left.length+I.right.length)
  space : ans.peak≤billed_*(1+I.left.length+I.right.length)
  live : publicOps.space ans.state≤billed_*(1+I.left.length+I.right.length)
theorem initial (legal : I.Legal)
    (lhs : u.reg 0=head A) (rhs : u.reg 1=head B) (a : Chain u.heap 1 A) (b : Chain u.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right) :
    ∃t m dir l r es ids,PaperReplace.buildSources.Runs u t (112*(A.length+B.length)+94)
      (u.size+2*(A.length+B.length)+3) ∧ Initial u m I dir l r A B es ∧
      t.reg 9=.ptr dir ∧ Allocated m.heap t.heap ids ∧
      Nodes SharedHandle.Creation.program t.heap (t.reg 2) ids (I.visible.map (locate es)) ∧
      ∃time peak, Handle.Started I (locate es) time peak := by
  obtain ⟨res,ev,dir,l,r,es,state,vals,work,peak,space,keys,fresh,frame,hidden⟩ :=
    run_framed_clean ⟨u.reg,u.heap⟩ I legal A B lhs rhs a b nd pa pb
  have start := Handle.Started.framed (I:=I) (g:=locate es) (time:=res.time)
    (peak:=res.peak-u.size+2*(I.left.length+I.right.length))
    ⟨u.reg,u.heap⟩ res res.state.heap dir l r A B es lhs rhs a b ev vals state rfl rfl rfl
  obtain ⟨last,call,⟨ids,nodes,unique,heap⟩,time,size⟩ := ev
  let t : Local := ⟨last.reg,last.heap⟩
  have al : Allocated res.state.heap last.heap ids := by rw [heap];exact raw_allocated nodes unique
  have run : PaperReplace.buildSources.Runs u t call.time call.space :=
    ⟨last.pc,call.halted,Branch.trace_call call⟩
  have root := state.roots.current
  rw [heap] at root
  rw [vals] at nodes
  exact ⟨t,_,dir,l,r,es,ids,run.mono (time ▸ work) (size ▸ peak),
    ⟨state,hidden,frame,fresh,keys,space⟩,root,al,nodes,_,_,start⟩

theorem receipt {s : Local} (legal : I.Legal)
    (lhs : s.reg 0=head A) (rhs : s.reg 1=head B) (a : Chain s.heap 1 A) (b : Chain s.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right)
    (bases : BasesFrom D A B) :
    ∃t m dir l r es out,Init.create.Runs s t (createCost (A.length+B.length) I.visible.length)
      (s.size+2*(A.length+B.length)+3) ∧
      Created D s t m I dir l r A B es out ∧ (∃time peak, Handle.Started I (locate es) time peak) := by
  obtain ⟨v,w,dir,l,r,es,ids,run,raw,root,allocation,packet,start⟩ :=
    initial legal lhs rhs a b nd pa pb
  have mem (q) (hq : q∈I.visible) := points_of_ready raw.ready (upperVertices_subset _ (mem_upperChain.mp hq))
  have distinct : I.visible.Nodup := (upperChain_increasing I.points).imp (fun h e => h.ne (congrArg Prod.fst e))
  have unique := distinct.map_on (f:=locate es) fun x hx y hy => raw.ready.indexed.uniqueHandle _ (mem x hx) _ (mem y hy)
  have live (q) (hq : q∈I.visible) : locate es q∈w.heap.keys :=
    SharedHandle.Retained.read_live (raw.ready.indexed.refs _ (mem _ hq)).2.2.1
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
    ⟨init,merger,ext,(adapter_root adapter).trans ((preserves step).trans root),out,chain,names,data,?_,?_⟩,start⟩
  · rw [addr];exact new_cells allocated
  · have len : ids.length=I.visible.length := by simp [←addr,←names]
    rw [Store.size,keys,allocated.size,len]


end Startup

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
