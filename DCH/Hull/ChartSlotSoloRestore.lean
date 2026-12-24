module

public import DCH.Hull.ChartSlotSoloRecover
import Mathlib.Tactic

/-! A currently visible locator supplies the full portal certificate for the next descent. Counted threads then compose this portal and the lower path. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.SharedHandle.Retained (read_live)
variable {I : Merger.Inputs} {regs : FingerTree.Code.Registers} {dir l r node slot : ℕ}
  {A B : List Cell} {es : List Item}

theorem published
    (old : Merger.Physical.SharedHandle.Creation.Ready ⟨regs,H⟩ I dir l r A B es)
    (head : FingerTree.Code.read H node 0=some (.ptr dir))
    (seen : p∈I.visible) (loc : FingerTree.Code.read H slot 3=some (.ptr (locate es p))) :
    Wire.Published H p node slot (locate es p) dir := by
  have mem := upperVertices_subset _ (mem_upperChain.mp seen)
  change p∈I.left.toFinset∪I.right.toFinset at mem
  have side : ∃d,p∈I.side d :=
    (Finset.mem_union.mp mem).elim (fun h => ⟨false,List.mem_toFinset.mp h⟩)
      (fun h => ⟨true,List.mem_toFinset.mp h⟩)
  obtain ⟨d,h⟩ := side
  obtain ⟨x,hx,rfl⟩ := old.find h
  obtain ⟨e,he,_,pt,addr⟩ := old.members hx
  obtain ⟨⟨a,v⟩,_,ptr,mark⟩ := old.refs e he
  obtain ⟨side,c,oc,base⟩ := v.owned
  obtain ⟨eq,_,r,lk,xx,yy⟩ := v.rows _ _ oc
  rw [base] at lk
  rw [eq,←pt] at xx yy
  rw [←pt,Merger.Physical.SharedHandle.Creation.markWord,ite_eq_left seen,addr] at mark
  rw [addr] at loc ⊢
  exact ⟨loc,head,ptr,mark,a,v.primary,Option.map_eq_some_iff.mpr ⟨_,lk,xx⟩,
    Option.map_eq_some_iff.mpr ⟨_,lk,yy⟩⟩

theorem Counted.ancestor (h : Counted H node A)
    (edge : ∀x∈A,FingerTree.Code.read H x.addr 2=some (.ptr node)) (mem : y∈A) :
    Ancestor H node := by
  cases A with
  | nil => cases mem
  | cons x xs =>
    exact ⟨⟨x.addr,x.base,Wire.thread_head h.chain,Wire.current h.chain.cells edge List.mem_cons_self⟩,
      _,h.count⟩

theorem Counted.step (h : Counted H node A)
    (edge : ∀x∈A,FingerTree.Code.read H x.addr 2=some (.ptr node)) (mem : y∈A)
    (link : FingerTree.Code.read H y.addr 5=some (.ptr i)) (portal : Portal H node y.addr j)
    (path : Vertical H y.base j i n) : Vertical H y.base node y.addr (n+1) :=
  .push (Wire.current h.chain.cells edge mem) (h.ancestor edge mem) link portal path

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
