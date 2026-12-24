module

public import DCH.Merger.Machine.ScanPivotNativeBuild
import Mathlib.Tactic

/-! A ten-register, nine-field creation with public witnesses. It returns a state that enters subsequent calls and an ordered caller-owned chain on the same physical heap. -/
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

theorem Initial.published (raw : Initial s m I dir l r A B es)
    (flags : ∀q∈I.visible,FingerTree.Code.read (publicFields m.heap I (locate es)) (locate es q) 2=some (.ptr (locate es q))) :
    Initial s ⟨m.regs,publicFields m.heap I (locate es)⟩ I dir l r A B es := by
  have size : (publicFields m.heap I (locate es)).keys=m.heap.keys := by simp [publicFields]
  refine ⟨PaperReplace.ready_initialized raw.ready flags,?_,?_,raw.private_,size.trans raw.keys,?_⟩
  · intro q hq hidden
    have off : locate es q∉I.visible.map (locate es) := by
      intro hit
      obtain ⟨z,hz,id⟩ := List.mem_map.mp hit
      have hz_ := points_of_ready raw.ready (upperVertices_subset _ (mem_upperChain.mp hz))
      exact hidden (raw.ready.indexed.uniqueHandle _ hz_ _ (points_of_ready raw.ready hq) id ▸ hz)
    exact (PaperReplace.public_frame _ _ _ _ _ (.inl off)).trans (raw.clean q hq hidden)
  · intro i row lk skip
    have outside : i∉I.visible.map (locate es) := by
      intro hit
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hit
      obtain ⟨e,he,_,id⟩ := raw.ready.item (points_of_ready raw.ready (upperVertices_subset _ (mem_upperChain.mp hq)))
      exact raw.private_ _ (List.mem_append_right _ (id ▸ List.mem_map_of_mem (f:=Item.addr) he))
        (Finmap.mem_of_lookup_eq_some lk)
    have fields (f : Fin 9) : FingerTree.Code.read (publicFields m.heap I (locate es)) i f=some (row f) := by
      rw [PaperReplace.public_frame _ _ _ _ _ (.inl outside)]
      simp [FingerTree.Code.read,raw.frame _ _ lk skip]
    obtain ⟨actual,at_,_⟩ := fetch (fields 0)
    have eq : actual=row := funext fun f => by simpa [FingerTree.Code.read,at_] using fields f
    exact eq ▸ at_
  · simpa only [size] using raw.space

theorem Stored_copy (base : Stored D dir l r A B I loc h) (more : Extends h k) :
    Stored D dir l r A B I loc k :=
  ⟨base.1.extended more,fun q hq hid => Extends.read more (base.2 q hq hid)⟩

def create : Routine 10 9 := .seq 0 PaperReplace.buildSources (.seq 0 boot MergerOutput.adapter)
def createCost (n m : ℕ) := 112*n+94+1+(initCost m+1+(7*m+4))

structure Created (D : Physical.Directory) (s t : Local) (m : Memory)
    (I : Inputs) (dir l r : ℕ) (A B : List Cell) (es : List Item) (out : List Cell) : Prop where
  permanent : Initial s m I dir l r A B es
  merger : Stored D dir l r A B I (locate es) m.heap
  extra : Extends m.heap t.heap
  root : t.reg 9=.ptr dir
  front : t.reg 0=head out
  chain : Chain t.heap 1 out
  points : out.map Cell.point=I.visible
  refs : ∀c∈out,c.base=D.base c.point ∧ FingerTree.Code.read t.heap c.addr 3=some (.ptr (locate es c.point))
  output : ∀i∈out.map Cell.addr,i∉m.heap.keys
  allocated : t.size=m.heap.keys.card+I.visible.length

theorem Created.transfer {t : Local} (out : Created D s t m I dir l r A B es xs) :
    Transfer D t.heap I.visible (t.reg 0) (publicTable (locate es) t.heap)
      (Stored D dir l r A B I (locate es)) :=
  ⟨m.heap,xs,out.merger,out.extra,out.front,out.chain,out.points,out.refs,out.output⟩

theorem create_runs (legal : I.Legal)
    (lhs : s.reg 0=head A) (rhs : s.reg 1=head B) (a : Chain s.heap 1 A) (b : Chain s.heap 1 B)
    (nd : (addresses A B).Nodup) (pa : A.map Cell.point=I.left) (pb : B.map Cell.point=I.right)
    (bases : BasesFrom D A B) :
    ∃t m dir l r es out,create.Runs s t (createCost (A.length+B.length) I.visible.length)
      (s.size+2*(A.length+B.length)+3) ∧
      Created D s t m I dir l r A B es out := by
  obtain ⟨v,w,dir,l,r,es,ids,run,raw,root,allocation,packet⟩ :=
    first_stage legal lhs rhs a b nd pa pb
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
    init,merger,ext,(adapter_root adapter).trans ((preserves step).trans root),out,chain,names,data,?_,?_⟩
  · rw [addr];exact new_cells allocated
  · have len : ids.length=I.visible.length := by simp [←addr,←names]
    rw [Store.size,keys,allocated.size,len]

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
