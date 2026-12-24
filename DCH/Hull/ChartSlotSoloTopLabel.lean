module

public import DCH.Hull.ChartSlotSoloTopTrace
import Mathlib.Tactic

/-! With an empty extractor, every left-source occurrence has exactly one live, marked locator and no right owner. The properties of the heap fields imply uniqueness. -/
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

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open Promotion (Token)
open Merger.Physical.SharedHandle.Creation (Reserved markWord)
open Merger.Physical.SharedHandle (Directory)
variable {h : ℕ} {S : Finset Point} {regs : FingerTree.Code.Registers} {es : List Item}

def side (S : Finset Point) := inputsAt false S ∅

theorem empty : UpperChain ∅=[] := List.eq_nil_iff_forall_not_mem.mpr (fun a ha =>
  Finset.notMem_empty a (upperVertices_subset _ (mem_upperChain.mp ha)))

theorem visible (S : Finset Point) : (side S).visible=UpperChain S := by
  simp [side]

abbrev State (H : Rows 9) (regs : FingerTree.Code.Registers) (S : Finset Point)
    (dir l r : ℕ) (A : List Cell) (es : List Item) :=
  Merger.Physical.SharedHandle.Creation.Ready ⟨regs,H⟩ (side S) dir l r A [] es

structure Label (H : Rows 9) (dir l r : ℕ) (x : Cell) (h : ℕ) : Prop
    extends Token H dir x h where
  off : h∉[dir,l,r]
  separate : h≠x.addr

theorem label (old : State H regs S dir l r X es) (hx : x∈X) :
    Label H dir l r x (locate es x.point) := by
  obtain ⟨e,he,at_,_,eq⟩ := old.members (d:=false) hx
  obtain ⟨⟨b,ref⟩,owner,back,mark⟩ := old.refs e he
  rw [eq]
  have src : e.group.owners.atSide true=none := by
    cases row : e.group.owners.atSide true with
    | none => rfl
    | some y =>
      have hit : y∈es.filterMap (fun a => a.group.owners.atSide true) := List.mem_filterMap.mpr ⟨_,he,row⟩
      rw [old.side true] at hit;cases hit
  have base : b=x.base := by
    obtain ⟨d,c,h,bc⟩ := ref.owned
    cases d
    · rw [at_] at h;cases h;exact bc.symm
    rw [src] at h;cases h
  have pt : x.point=e.group.primary.point := (ref.rows _ _ at_).1
  have seen : e.group.primary.point∈(side S).visible := by
    rw [visible,←pt]
    change x.point∈(side S).left
    rw [←old.left];exact List.mem_map_of_mem hx
  have left := ref.shell false
  have right := ref.shell true
  rw [at_] at left
  rw [src] at right
  rw [markWord,ite_eq_left seen,←pt,eq] at mark
  have private_ := old.privateHeaders _ he
  refine ⟨⟨owner _ _ at_,?_,mark,left,right,back⟩,?_,?_⟩
  · rw [←base];exact ref.primary
  · simp [private_.1,private_.2.1,private_.2.2]
  · intro addr
    exact old.separate (List.mem_map_of_mem he)
      (List.mem_map.mpr ⟨x,List.mem_append_left _ hx,addr.symm⟩)

theorem Label.injective (a : Label H dir l r x i) (b : Label H dir l r y j)
    (eq : i=j) : x.addr=y.addr := by
  subst j
  exact Word.ptr.inj (Option.some.inj (a.left.symm.trans b.left))

theorem Label.avoids (a : Label H dir l r x i) (b : Label H dir l r y j) : i≠y.addr := by
  intro eq
  have left := a.seen
  rw [eq,b.owner] at left
  exact b.separate (Word.ptr.inj (Option.some.inj left))

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
