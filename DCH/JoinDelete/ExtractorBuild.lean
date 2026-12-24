module

public import DCH.JoinDelete.ExtractorPair
public import DCH.JoinDelete.ExtractorPreserve
import Mathlib.Tactic

/-! Build the full public index inside CheckExtractor. The routine copies
both operand lists before creating their source threads. It keeps the
parent's existing chain and both child addresses available for installation. -/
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

namespace Refresh
open SharedHandle.Creation ExtractorSources
open Merger.Physical.BridgeCode (ops)

def build : Routine 16 9 := .seq 0 ExtractorSources.program (Init.create.bank 6)

structure Made (m n : Mem) (D : Physical.Directory) (I : Inputs)
    (retained : Memory) (dir l r : ℕ) (A B out : List Cell) (es : List Item) (ans : CallResult Cache) : Prop where
  kept : Extends m.heap retained.heap
  extra : Extends retained.heap n.heap
  ready : Ready retained I dir l r A B es
  physical : Stored D dir l r A B I (locate es) retained.heap
  logical : publicOps.create I.left I.right ans
  rep : layout ans.state I ⟨locate es,publicOps.read ans.state⟩
  output : n.reg 0=head out
  chain : Chain n.heap 1 out
  points : out.map Cell.point=I.visible
  refs : ∀c∈out,c.base=D.base c.point ∧ FingerTree.Code.read n.heap c.addr 3=some (.ptr (locate es c.point))
  separate : ∀i∈out.map Cell.addr,i∉retained.heap.keys
  fresh : ∀i∈addresses A B,i∉m.heap.keys
  private_ : ∀i∈[dir,l,r]++es.map Item.addr,i∉m.heap.keys
  owner : n.reg 11=m.reg 11
  node : n.reg 12=m.reg 12
  outer : n.reg 15=m.reg 15

theorem build_runs (m : Mem) (D : Physical.Directory) {node parent S T} (left outer : List Cell) {c tail}
    (lhs : Thread m.heap node left) (rhs : Thread m.heap parent outer)
    (inner : JoinVisibility.HullList D m.heap S left) (hull : JoinVisibility.HullList D m.heap T outer)
    (hd : outer=c::tail) (owner : FingerTree.Code.read m.heap c.addr 2=some (.ptr parent))
    (child : m.reg 12=.ptr node) (cur : m.reg 15=head outer) :
    ∃n w dir l r A B out es ans,
      build.Runs m n (163*(left.length+outer.length)+176) (m.size+3*(left.length+outer.length)+3) ∧
      Made m n D (inputsAt false S T) w dir l r A B out es ans := by
  obtain ⟨row,lk,field⟩ := fetch owner
  let u := ((m.put 13 (.ptr parent)).put 9 (.ptr node)).put 1 .nil
  have init : leftArgs.exec m=some u := by
    simp [leftArgs,BridgeCode.ops,BridgeCode.Script.exec,BridgeCode.Atom.exec,Assignment.eval,cur,hd,head,lk,field,child,u,Store.put,Function.update]
  obtain ⟨k,X,Y,copy_,fresh,ax,by_,argL,argR,own,childNode,_,last⟩ :=
    copy_pair leftArgs m D left outer lhs rhs inner hull child (by decide) init
  have origins : BasesFrom D X Y := fun c hc => (List.mem_append.mp hc).elim (ax.handles c) (by_.handles c)
  let J := inputsAt false S T
  obtain ⟨t,dir,l,r,ans,loc,created⟩ := native_create (I:=J) (u:=Store.base (K:=6) k)
    (by simp [J,inputsAt,Inputs.Legal]) argL argR ax.chain by_.chain fresh.fresh.1 ax.points by_.points origins
  obtain ⟨w,es,out,issued,name⟩ := created.retained
  let n := t.extend (Store.extra (R:=10) (K:=6) k)
  have go := Init.create.bank_runs (Store.extra (R:=10) (K:=6) k) created.native
  rw [Store.extend_base,created.cost] at go
  have old : Extends m.heap w.heap := fun i row lk =>
    issued.permanent.frame i row (fresh.extends _ _ lk) (fun inc => fresh.fresh.2 i inc (Finmap.mem_of_lookup_eq_some lk))

  have sameL : X.length=left.length := by simpa using congrArg List.length (ax.points.trans inner.points.symm)
  have sameR : Y.length=outer.length := by simpa using congrArg List.length (by_.points.trans hull.points.symm)
  have total : J.visible.length≤left.length+outer.length := by
    rw [←sameL,←sameR]
    have count := visible_length J
    simpa [J,inputsAt,←ax.points,←by_.points] using count
  have eq : loc=⟨locate es,publicOps.read ans.state⟩ := by
    have val := created.pair.1.2.1
    cases loc
    exact congr (congrArg LocatorTable.mk name) val
  refine ⟨n,w,dir,l,r,X,Y,out,es,ans,(Routine.seq_runs 0 copy_ go).mono ?_ ?_,
    old,issued.extra,issued.permanent.ready,issued.merger,created.executed,eq ▸ created.pair.1,issued.front,
    issued.chain,issued.points,issued.refs,issued.output,fresh.fresh.2,?_,own,childNode.trans child.symm,last⟩
  · unfold creationFee;omega
  · have size := copy_.output_size
    change max _ (k.size+2*(X.length+Y.length)+3)≤_
    omega
  · exact fun i hi oldMem => issued.permanent.private_ _ hi (fresh.extends.keys oldMem)

end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
