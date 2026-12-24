module

public import DCH.Hull.ChartSlotWireLevels
import Mathlib.Tactic

/-! The parent argument recovered through an installed occurrence is the handle published by the same native creation. Its directory, visible mark and point coordinates survive the vertical linking writes. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open JoinDelete
open Merger.Physical.SharedHandle.Alignment (locate)
variable {S T : Finset Point} {l r child leaf root dir slot handle : ℕ}

/-- This is the part of a merger receipt that the caller can use before
opening the merger's private source representation. -/
structure Published (H : Rows 9) (p : Point) (node slot handle dir : ℕ) : Prop where
  handleAt : word H slot 3=some (.ptr handle)
  directory : word H node 0=some (.ptr dir)
  parent : word H handle 8=some (.ptr dir)
  marked : word H handle 2=some (.ptr handle)
  name : ∃b,word H handle 0=some (.ptr b) ∧ word H b 0=some (.scalar p.1) ∧
    word H b 1=some (.scalar p.2)

theorem published {I : Merger.Inputs}
    (cache : JoinFork.Cache H J I dir Y) (edits : Scanned J K Z)
    (kept : ∀i∈cache.rows,K.lookup i=J.lookup i)
    (top : JoinLevel.Root K n dir l r Y) (hy : y∈Y) (hit : y.point∈I.visible) :
    Published K y.point n y.addr (locate cache.entries y.point) dir := by
  have src := upperVertices_subset _ (mem_upperChain.mp hit)
  have either : ∃s,y.point∈I.side s := by
    change y.point∈I.left.toFinset∪I.right.toFinset at src
    exact (Finset.mem_union.mp src).elim
      (fun h => ⟨false,List.mem_toFinset.mp h⟩) (fun h => ⟨true,List.mem_toFinset.mp h⟩)
  obtain ⟨s,hs⟩ := either
  obtain ⟨v,hv,pt⟩ := cache.ready.find hs
  obtain ⟨e,he,_,name,addr⟩ := cache.ready.members hv
  rw [pt] at name addr
  obtain ⟨⟨b,valid⟩,_,back,seen⟩ := cache.ready.refs e he
  have live : e.addr∈cache.rows :=
    List.mem_append_right _ (List.mem_map_of_mem he)
  have same (f) (w) (h : word cache.retained.heap e.addr f=some w) :
      word K e.addr f=some w := by
    rw [word,FingerTree.Code.read,kept _ live]
    exact Merger.Physical.SourceSplice.Extends.read cache.after_ h
  refine ⟨(edits.2.2 _ _ (by decide) (by decide)).trans (cache.locators _ hy),
    Option.map_eq_some_iff.mpr ⟨_,top.data,rfl⟩,?_,?_,?_⟩
  · rw [addr];exact same _ _ back
  · rw [←name] at seen
    rw [Merger.Physical.SharedHandle.Creation.markWord,ite_eq_left hit,addr] at seen
    rw [addr];exact same _ _ seen
  · obtain ⟨side,q,owner,base⟩ := valid.owned
    obtain ⟨point,_,v_,rd,xx,yy⟩ := valid.rows _ _ owner
    rw [point,←name] at xx yy
    rw [base] at rd
    obtain ⟨row,here,x,y'⟩ := edits.fields (cache.after_ _ _ rd)
    rw [addr]
    exact ⟨b,same _ _ valid.primary,Option.map_eq_some_iff.mpr ⟨_,here,x.trans xx⟩,
      Option.map_eq_some_iff.mpr ⟨_,here,y'.trans yy⟩⟩

theorem Wired.location_low (q : Wired H K d S T A B l r child leaf root)
    (hy : y∈q.fork.lower) :
    Published K y.point child y.addr (locate q.fork.lowerCache.entries y.point) q.fork.childDir := by
  apply published q.fork.lowerCache q.edit
    (fun i hi => q.unchanged (List.mem_append_left _ hi)) q.lowerLevel hy
  rw [inputsAt_visible,←q.fork.lowerHull.points];exact List.mem_map_of_mem hy

theorem Wired.location_high (q : Wired H K d S T A B l r child leaf root)
    (hy : y∈q.fork.upper) :
    Published K y.point root y.addr (locate q.fork.upperCache.entries y.point) q.fork.topDir := by
  apply published q.fork.upperCache q.edit
    (fun i hi => q.unchanged (List.mem_append_right _ hi)) q.parent hy
  rw [inputsAt_visible,Finset.union_empty,←q.fork.upperHull.points];exact List.mem_map_of_mem hy

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
