module

public import DCH.Hull.ChartSlotWireCache
import Mathlib.Tactic

/-! Only the six fields used by directory, source threads and locators are needed on cache rows. Coordinate bases may lose their leaf inverse without invalidating a merger. -/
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

open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Creation (headers)
open Merger.Physical.SharedHandle.Alignment (Item addresses)
open Merger.Physical.SourceSplice (build_chain)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Creation (cells)
variable {I : Merger.Inputs} {dir l r : ℕ} {m : FingerTree.Code.Memory} {es : List Item}

theorem ready_read (old : Merger.Physical.SharedHandle.Creation.Ready m I dir l r A B es)
    (rows_ : ∀i∈[dir,l,r]++addresses A B++es.map Item.addr,∀f : Fin 9,
      f≠5 → f≠6 → f≠7 → word K i f=word m.heap i f)
    (base : ∀c∈A++B,∀f : Fin 9, f=0 ∨ f=1 → word K c.base f=word m.heap c.base f) :
    Merger.Physical.SharedHandle.Creation.Ready ⟨m.regs,K⟩ I dir l r A B es := by
  have on_ {i} (hi : i∈[dir,l,r]) := rows_ i (List.mem_append_left _ (List.mem_append_left _ hi))
  have root (d : Bool) := on_ (i:=headers l r d) (by cases d <;> simp [headers])
  have shell {c : Cell} (mem : c∈A++B) :=
    rows_ c.addr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem)))
  have thread (d : Bool) : Thread K (headers l r d) (cells d A B) := by
    have was : Thread m.heap (headers l r d) (cells d A B) := by
      cases d;exact old.roots.leftSource;exact old.roots.rightSource
    have copy_ {i} (hi : i∈headers l r d::(cells d A B).map Cell.addr) :
        ∀f : Fin 9,f≠5 → f≠6 → f≠7 → word K i f=word m.heap i f := by
      rcases List.mem_cons.mp hi with eq|hit
      · exact eq ▸ root d
      · obtain ⟨c,inc,rfl⟩ := List.mem_map.mp hit
        exact shell (Merger.Physical.SharedHandle.Retained.side_in inc)
    have front := was.forward.copy fun _ hi => copy_ hi 1 (by decide) (by decide) (by decide)
    refine ⟨front,was.backward.copy (fun _ hi => copy_ (by simpa using hi) 8
      (by decide) (by decide) (by decide)),was.unique,build_chain _ front.2 ?_⟩
    intro c hc
    have both := Merger.Physical.SharedHandle.Retained.side_in hc
    have prior := Merger.Physical.SharedHandle.Retained.payload_old old both
    exact ⟨(shell both 0 (by decide) (by decide) (by decide)).trans prior.1,base_copy prior.2 (base _ both)⟩
  have dir_ : Merger.Physical.SharedHandle.Directory K dir (headers l r) :=
    ⟨fun d => (on_ (i:=dir) (by simp) _ (by cases d <;> decide)
      (by cases d <;> decide) (by cases d <;> decide)).trans (old.directory.header d),
      fun d => (root d _ (by decide) (by decide) (by decide)).trans (old.directory.parent d)⟩
  refine ⟨old.legal,⟨old.roots.current,dir_.header false,dir_.header true,thread false,thread true⟩,dir_,
    old.left,old.right,old.shells,old.handles,old.points,old.side,?_,old.reserved,old.separate,old.privateHeaders⟩
  intro e he
  obtain ⟨⟨b,v⟩,bk,parent,mark⟩ := old.refs e he
  have hand := rows_ e.addr (List.mem_append_right _ (List.mem_map_of_mem he))
  have member {d c} (oc : e.group.owners.atSide d=some c) : c∈A++B := by
    have hi : c∈(if d then B else A) := old.side d ▸ List.mem_filterMap.mpr ⟨e,he,oc⟩
    exact Merger.Physical.SharedHandle.Retained.side_in hi
  refine ⟨⟨b,⟨⟨(hand _ (by decide) (by decide) (by decide)).trans v.primary,
    fun d => (hand _ (by cases d <;> decide) (by cases d <;> decide) (by cases d <;> decide)).trans (v.shell d)⟩,
    v.owned,?_⟩⟩,fun d c oc => (shell (member oc) _ (by decide) (by decide) (by decide)).trans (bk d c oc),
    (hand _ (by decide) (by decide) (by decide)).trans parent,
    (hand _ (by decide) (by decide) (by decide)).trans mark⟩
  intro d c oc
  obtain ⟨p,addr,pt⟩ := v.rows d c oc
  exact ⟨p,(shell (member oc) _ (by decide) (by decide) (by decide)).trans addr,base_copy pt (base _ (member oc))⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
