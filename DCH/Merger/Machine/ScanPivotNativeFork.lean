module

public import DCH.Merger.Machine.ScanPivotNativeCreate
import Mathlib.Tactic

/-! Use the two physical child headers and the shared caller directory. Copy the child chains, initialize the merger on their private spines, then attach the visible output at the parent. -/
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

theorem clock_create (n m : ℕ) : createCost n m=112*n+43*m+141 := by
  change 112*n+94+1+(clearGuards.cost+1+(enterStitch.cost+1+
    (m*(rowStep.cost+2)+1+1+footStep.cost)+1+
    (enterMark.cost+1+(m*(markStep.cost+2)+1)))+1+(7*m+4))=_
  have base : 94+1+(clearGuards.cost+1+(enterStitch.cost+1+
    (0+1+1+footStep.cost)+1+(enterMark.cost+1+(0+1)))+1+(0+4))=141 := by decide
  have step : rowStep.cost+2+(markStep.cost+2)+7=43 := by decide
  have mult := congrArg (fun i => m*i) step
  simp only [Nat.mul_add] at mult ⊢
  omega

structure Primed (h k : Storage) (D : Physical.Directory) (I : Inputs) (dir : ℕ) (out : List Cell) where
  retained : Memory
  l : ℕ
  r : ℕ
  a : List Cell
  b : List Cell
  entries : List Item
  before : Extends h retained.heap
  after_ : Extends retained.heap k
  ready : Ready retained I dir l r a b entries
  stored : Stored D dir l r a b I (locate entries) retained.heap
  fresh : ∀i∈owned dir l r a b entries,i∉h.keys
  output : ∀i∈out.map Cell.addr,i∉retained.heap.keys
  locators : LocatorPublication.Published k (locate entries) out

variable {S T : Finset Point}

def pair : Routine 16 9 :=
  .seq 0 (ExtractorSources.programWith JoinFork.arguments) (create.bank 6)

theorem pair_runs (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r) :
    ∃ n dir out,pair.Runs m n (163*(A.length+B.length)+176) (m.size+3*(A.length+B.length)+3) ∧
      JoinVisibility.HullList D n.heap (S∪T) out ∧
      Nonempty (Primed m.heap n.heap D (inputsAt false S T) dir out) ∧
      n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ n.reg 12=.ptr l ∧ n.reg 15=.ptr r := by
  have start : JoinFork.arguments.exec m=some (((m.put 13 (.ptr r)).put 9 (.ptr l)).put 1 .nil) := by
    simp [JoinFork.arguments,ops,Script.exec,Atom.exec,Assignment.eval,leftReg,rightReg,Store.put,Function.update]
  obtain ⟨k,X,Y,copy_,fresh,ax,by_,argL,argR,_,node,_,last⟩ :=
    ExtractorSources.copy_pair JoinFork.arguments m D A B lhs rhs a b leftReg (by decide) start
  have origins : BasesFrom D X Y := fun c hc => (List.mem_append.mp hc).elim (ax.handles c) (by_.handles c)
  let J := inputsAt false S T
  obtain ⟨t,mem,dir,lh,rh,es,out,run,issued⟩ := create_runs (I:=J) (s:=Store.base (K:=6) k)
    (by simp [J,inputsAt,Inputs.Legal]) argL argR ax.chain by_.chain fresh.fresh.1 ax.points by_.points origins
  let n := t.extend (Store.extra (R:=10) (K:=6) k)
  have entered := create.bank_runs (Store.extra (R:=10) (K:=6) k) run
  rw [Store.extend_base,clock_create] at entered
  have old : Extends m.heap mem.heap := fun i row lk =>
    issued.permanent.frame i row (fresh.extends _ _ lk) (fun inc =>
      fresh.fresh.2 i inc (Finmap.mem_of_lookup_eq_some lk))
  have sameL : X.length=A.length := by simpa using congrArg List.length (ax.points.trans a.points.symm)
  have sameR : Y.length=B.length := by simpa using congrArg List.length (by_.points.trans b.points.symm)
  have count := visible_length J
  have total : J.visible.length≤A.length+B.length := by
    rw [←sameL,←sameR]
    simpa [J,inputsAt,←ax.points,←by_.points] using count
  refine ⟨n,dir,out,(Routine.seq_runs 0 copy_ entered).mono (by omega) ?_,
    ⟨issued.chain,issued.points.trans (inputsAt_visible _ _ _),fun _ hc => (issued.refs _ hc).1⟩,
    ⟨⟨mem,lh,rh,X,Y,es,old,issued.extra,issued.permanent.ready,issued.merger,?_,
      issued.output,fun _ hc => (issued.refs _ hc).2⟩⟩,issued.front,issued.root,node,last.trans rightReg⟩
  · have size := copy_.output_size
    change max _ (k.size+2*(X.length+Y.length)+3)≤_
    omega
  · intro i hi live
    rcases List.mem_append.mp hi with core|handles
    · rcases List.mem_append.mp core with header|shell
      · exact issued.permanent.private_ _ (List.mem_append_left _ header) (fresh.extends.keys live)
      · exact fresh.fresh.2 _ shell live
    · exact issued.permanent.private_ _ (List.mem_append_right _ handles) (fresh.extends.keys live)

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
