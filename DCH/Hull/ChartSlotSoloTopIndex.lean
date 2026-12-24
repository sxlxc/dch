module

public import DCH.Hull.ChartSlotSoloTopLabel
import Mathlib.Tactic

/-! Reconstruct the ordinary merger representation from the concrete left-only table. The logical item list uses the addresses already stored in source field 2. -/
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

open Merger.Physical.SharedHandle.Creation (Reserved markWord)
variable {S : Finset Point} {regs : FingerTree.Code.Registers}

structure Index (H : Rows 9) (regs : FingerTree.Code.Registers) (S : Finset Point)
    (dir l r : ℕ) (X : List Cell) : Prop where
  current : regs 9=.ptr dir
  directory : Merger.Physical.SharedHandle.Directory H dir (headers l r)
  left : Thread H l X
  right : Thread H r []
  reserved : Merger.Physical.SharedHandle.Creation.Reserved dir l r X []
  points : X.map Cell.point=UpperChain S
  names : ∀x∈X,∃h,Label H dir l r x h

def idOf (H : Rows 9) (x : Cell) : ℕ :=
  match FingerTree.Code.read H x.addr 2 with
  | some (.ptr i) => i
  | _ => 0

def item (H : Rows 9) (x : Cell) : Item := ⟨.left x,idOf H x⟩

theorem idOf_eq (h : Label H dir l r x i) : idOf H x=i := by rw [idOf,h.owner]

theorem Index.identifies (ok : Index H regs S dir l r X) (hx : x∈X) :
    Label H dir l r x (idOf H x) := by
  obtain ⟨h,label⟩ := ok.names x hx
  rw [idOf_eq label];exact label

theorem Index.compile (ok : Index H regs S dir l r X) :
    State H regs S dir l r X (X.map (item H)) := by
  let es := X.map (item H)
  have points : (es.map (fun e => e.group.primary.point)).Nodup := by
    unfold es;rw [List.map_map]
    change (X.map Cell.point).Nodup
    rw [ok.points];exact (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have unique := (List.nodup_cons.mp ok.left.unique).2
  have handles : (es.map Item.addr).Nodup := by
    unfold es;rw [List.map_map]
    exact unique.of_map.map_on fun x hx y hy eq => List.inj_on_of_nodup_map unique hx hy
      ((ok.identifies hx).injective (ok.identifies hy) eq)
  refine ⟨by simp [side,Merger.Inputs.Legal,inputsAt],
    ⟨ok.current,ok.directory.header false,ok.directory.header true,ok.left,ok.right⟩,
    ok.directory,ok.points,empty.symm,by simpa [addresses] using unique,handles,points,?_,?_,
    ok.reserved,?_,?_⟩
  · intro d
    have order (X : List Cell) : (X.map (item H)).filterMap (fun e => e.group.owners.atSide d)=
        if d then [] else X := by
      induction X with
      | nil => cases d <;> rfl
      | cons x xs ih =>
        rw [List.map_cons,List.filterMap_cons,ih]
        cases d <;> rfl
    exact order X
  · intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    have name := ok.identifies hv
    have payload := Merger.Physical.SourceSplice.Chain.hasPayload ok.left.cells hv
    refine ⟨⟨v.base,⟨⟨name.name,?_⟩,⟨false,v,rfl,rfl⟩,?_⟩⟩,?_,name.parent,?_⟩
    · intro d;cases d
      · exact name.left
      · exact name.right
    · intro d x occ
      cases d
      · cases occ;exact ⟨rfl,payload⟩
      · cases occ
    · intro d x occ
      cases d
      · cases occ;exact name.owner
      · cases occ
    · have seen : (item H v).group.primary.point∈(side S).visible := by
        rw [visible,←ok.points];exact List.mem_map_of_mem hv
      rw [markWord,ite_eq_left seen,locate_mem points (List.mem_map_of_mem hv)]
      exact name.seen
  · intro i hi hit
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    rw [addresses,List.append_nil] at hit
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp hit
    exact (ok.identifies hv).avoids (ok.identifies hc) eq.symm
  · intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    have avoid := (ok.identifies hv).off
    exact ⟨fun h => avoid (by simp [show idOf H v=l from h]),
      fun h => avoid (by simp [show idOf H v=r from h]),
      fun h => avoid (by simp [show idOf H v=dir from h])⟩

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
