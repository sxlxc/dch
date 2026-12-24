module

public import DCH.Hull.ChartSlotPeelReserved
import Mathlib.Tactic

/-! Partition a represented join into its extractor and reusable hidden remainder. -/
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

variable {leaf : ℕ} {bs : List Bill}

open Peeling.Reserved (slots)

def extract : Descent.Program := .seq 0 Seal.call sweep

def charge (X : List Cell) (bs : List Bill) := 259*X.length+720+(bs.map Bill.charge).sum
def space (X : List Cell) (bs : List Bill) := 2*(X.length+1)+extra bs

structure Split (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (node leaf : ℕ) (frame : Rows 6)
    (X Y : List Cell) (l : Block rep) (s : Machine) (H : Rows 9) (m : Rows 6)
    (mate : ℕ → ℕ) (t : Machine) (J : Rows 9) (k : Rows 6)
    (next : ℕ → ℕ) (bs : List Bill) : Prop where
  ok : Descent.Ready t J next k frame
  closed : Lift.Closed J
  kept : Kept H m mate J k next
  safe : Cleanup.Safe s t
  root : t.reg 4=.ptr node
  locator : t.reg 36=.ptr leaf
  right : t.reg 35=head Y
  zero : t.reg 8=.nil
  tape : Copy J X Y
  fresh : ∀i∈Y.map Cell.addr,i∉H.keys
  book : Seal.Book J leaf Y
  hull : JoinVisibility.HullList d J (vertexFinset l.lines) Y
  guarded : ∃Z,∃r : Block rep,Family hs (ranks∪slots Y) ∅ d J r node Z ∧
    r.lines=left l.lines ∧ r.weight=l.weight
  issued : ∃K,Extends H K ∧ slots Y⊆K.keys ∧
    Cleanup.History hs (ranks∪slots Y) d node (left l.lines) K J l.lines (left l.lines) bs
  order : bs.map Bill.point=UpperChain l.lines
  levels : ∀q∈bs,2^q.sets.length=l.weight


theorem extract_runs (tree : Family hs ranks ∅ d H l node X) (joined : 1<l.weight)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (root : s.reg 4=.ptr node) :
    ∃t J k next Y leaf bs,
      extract.Runs s t (charge X bs) (s.size+space X bs) ∧
      Split hs ranks d node leaf frame X Y l s H m mate t J k next bs := by
  obtain ⟨a,w,K,mates,Y,leaf,start,ready,held,shut,sub,saved,copy,book,pos,top,addr,size,fresh⟩ :=
    Seal.call_runs ok closed tree.current.thread root
  obtain ⟨t,J,k,next,bs,run,result⟩ :=
    sweep_runs (Reserved.enlarge tree sub (Reserved.apart fresh) (Reserved.kept copy)) joined ready shut copy pos top
  have composed := Routine.seq_runs 0 start run
  have bound : begin_.cost≤21 := by decide
  exact ⟨t,J,k,next,Y,leaf,bs,composed.mono
    (by unfold charge cost;omega) (by unfold space;omega),
    result.ok,result.closed,held.trans result.kept,saved.trans result.safe,result.root,
    result.saved.trans addr,result.extract,result.zero,result.tape,fresh,
    book.keep copy result.tape result.unchanged,result.hull,result.lower,
    ⟨_,sub,Reserved.kept copy,result.issued⟩,result.order,result.levels⟩

variable (h : Split hs ranks d node leaf frame X Y l s H m mate t J k next bs)
include h

theorem Split.invoice :
    charge X bs+(bs.map Bill.reserve).sum ≤
      259*X.length+720+(bs.map Bill.credit).sum := by
  obtain ⟨_,_,_,log⟩ := h.issued
  exact (Nat.add_assoc _ _ _).le.trans (Nat.add_le_add_left log.invoice _)

theorem Split.lower :
    ∃Z,∃r : Block rep,Family hs ranks ∅ d J r node Z ∧
      r.lines=left l.lines ∧ r.weight=l.weight := by
  obtain ⟨Z,r,tree,lines,mass⟩ := h.guarded
  exact ⟨Z,r,Reserved.forget tree,lines,mass⟩

theorem Split.reserved (other : Family hs ranks ∅ d H r i A) (sep : Disjoint r.lines l.lines) :
    Family hs (ranks∪slots Y) ∅ d J r i A := by
  obtain ⟨_,sub,hold,log⟩ := h.issued
  exact log.other (Reserved.enlarge other sub (Reserved.apart h.fresh) hold) sep

theorem Split.other (other : Family hs ranks ∅ d H r i A) (sep : Disjoint r.lines l.lines) :
    Family hs ranks ∅ d J r i A := by
  exact Reserved.forget (h.reserved other sep)

theorem Split.balance :
    bs.length=X.length ∧ Y.length=X.length ∧
      Disjoint (left l.lines) (vertexFinset l.lines) ∧
      left l.lines ∪ vertexFinset l.lines=l.lines := by
  have size : Y.length=X.length := by simpa using congrArg List.length h.tape.points
  have eq : bs.map Bill.point=Y.map Cell.point := by
    rw [h.order,h.hull.points,JoinDelete.upperChain_vertices]
  refine ⟨?_,size,Finset.sdiff_disjoint,?_⟩
  · rw [←size];simpa using congrArg List.length eq
  apply Finset.sdiff_union_of_subset
  exact fun _ hp => upperVertices_subset _ (mem_vertexFinset.mp hp)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
