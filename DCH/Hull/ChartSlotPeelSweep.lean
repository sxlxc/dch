module

public import DCH.Hull.ChartSlotPeelLoop
import Mathlib.Tactic

/-! Physical extraction retains both pieces for the next parent merger. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Cleanup (Guard guarded guard_ guarded_exec Safe)

def begin_ : Fragment :=
  .seq (ops [.assignment (.copy 0 35),.assignment (.clear 34),.assignment (.clear 8)]) guard_

def first (s : Machine) : Machine := guarded (((s.put 35 (s.reg 0)).put 34 .nil).put 8 .nil)

def sweep : Descent.Program := .seq 0 (begin_.code 0) loop

def left (S : Finset Point) := S \ vertexFinset S

theorem begin_runs (s : Machine) :
    (begin_.code 0).Runs s (first s) begin_.cost s.size ∧ Guard (first s) := by
  obtain ⟨go,ready⟩ := guarded_exec (((s.put 35 (s.reg 0)).put 34 .nil).put 8 .nil)
  exact ⟨(begin_.sound 0 go).1,ready⟩

structure Peeled (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node : ℕ) (frame : Rows 6)
    (X Y : List Cell) (l : Block rep) (s : Machine) (H : Rows 9) (m : Rows 6)
    (mate : ℕ → ℕ) (t : Machine) (J : Rows 9) (k : Rows 6)
    (next : ℕ → ℕ) (bs : List Bill) : Prop where
  ok : Descent.Ready t J next k frame
  closed : Lift.Closed J
  kept : Kept H m mate J k next
  safe : Safe s t
  root : t.reg 4=.ptr node
  saved : t.reg 36=s.reg 36
  extract : t.reg 35=head Y
  zero : t.reg 8=.nil
  tape : Copy J X Y
  hull : JoinVisibility.HullList d J (vertexFinset l.lines) Y

  unchanged : Retained H J
  lower : ∃Z,∃r : Block rep,Family hs ranks ∅ d J r node Z ∧
    r.lines=left l.lines ∧ r.weight=l.weight
  issued : Cleanup.History hs ranks d node (left l.lines) H J l.lines (left l.lines) bs
  order : bs.map Bill.point=UpperChain l.lines
  levels : ∀q∈bs,2^q.sets.length=l.weight

set_option maxHeartbeats 600000 in
theorem sweep_runs (tree : Family hs ranks ∅ d H l node X) (joined : 1<l.weight)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (tape : Copy H X Y) (pos : s.reg 0=head Y) (root : s.reg 4=.ptr node) :
    ∃t J k next bs,
      sweep.Runs s t (begin_.cost+1+cost bs) (s.size+extra bs) ∧
      Peeled hs ranks d node frame X Y l s H m mate t J k next bs := by
  obtain ⟨beginGo,guarded_⟩ := begin_runs s
  have points := tree.current.hull.points
  have once : (X.map Cell.point).Nodup := by
    rw [points]
    exact (upperChain_increasing l.lines).imp (fun h e => h.ne (congrArg Prod.fst e))
  have remove : ∀x∈X,x.point∉left l.lines := by
    intro x hx h
    apply (Finset.mem_sdiff.mp h).2
    rw [mem_vertexFinset,←mem_upperChain,←points]
    exact List.mem_map_of_mem hx
  have stage : Walk hs ranks d node frame X X Y l (first s) H m mate :=
    ⟨tree,joined,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩,closed,tape,
      List.Subset.refl _,once,guarded_,pos,rfl,root,rfl⟩

  obtain ⟨t,J,k,next,Z,bs,r,go,safe,held,persist,kept,log,mass,depths,order,eq,protect,rows,post⟩ :=
    stage.runs remove
  have final := protect tape
  have remain : r.lines=left l.lines := by
    rw [eq,points,show (UpperChain l.lines).toFinset=vertexFinset l.lines by ext;simp];rfl
  rw [remain] at log
  have size : (first s).size=s.size := rfl
  refine ⟨t,J,k,next,bs,(Routine.seq_runs 0 beginGo go).mono (by omega) (by omega),
    post.ok,post.closed,kept,?_,post.root,persist,held.trans pos,post.zero,final,
    ⟨final.chain,?_,final.bases tree.current.hull.handles⟩,rows,⟨_,_,post.family,remain,mass⟩,
    log,order.trans points,depths⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact safe _ (by simp)
  rw [final.points,points,JoinDelete.upperChain_vertices]

theorem Peeled.balance {bs : List Bill}
    (post : Peeled hs ranks d node frame X Y l s H m mate t J k next bs) :
    begin_.cost+1+cost bs+(bs.map Bill.reserve).sum ≤
      begin_.cost+2+(bs.map Bill.credit).sum := by
  have inv := post.issued.invoice
  unfold cost;omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
