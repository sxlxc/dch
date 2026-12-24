module

public import DCH.Hull.ChartSlotGroveOperandFull
public import DCH.Hull.ChartSlotWirePrivate
import Mathlib.Tactic

/-! A constant-length downward path from each reported cell, through its private input occurrence. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace Operand
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




open JoinDelete.Physical
open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete (inputsAt)
open Merger.Physical (Base)


local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

namespace Index

open Merger.Physical.SharedHandle (Owners)
open Merger.Physical.SharedHandle.Creation (Ready)
open Merger.Physical.SharedHandle.Alignment (Item)
open Merger.Physical.BridgeCode (assign)
open Wire (Fixed Begun Scanned)
variable {m : FingerTree.Code.Memory} {I : Merger.Inputs} {entries : List Merger.Physical.SharedHandle.Alignment.Item}
    {P Q : List Vertex}

def Hop (H : Rows 9) (A B : List Vertex) (x : Vertex) :=
  ∃i j tag,Wire.word H x.addr 3=some (.ptr i) ∧ Wire.word H i 3=some tag ∧
    (if tag=Word.nil then Wire.word H i 4=some (.ptr j) else tag=.ptr j) ∧
    ∃e,∃y∈pair A B e,y.point=x.point ∧ Wire.word H j 7=some (.ptr y.addr)

theorem Hop.copy (route : Hop H A B x) (change : Scanned H K X) : Hop K A B x := by
  obtain ⟨i,j,tag,handle,link,shell,e,y,hy,pt,slot⟩ := route
  refine ⟨i,j,tag,(change.2.2 _ _ (by decide) (by decide)).trans handle,
    (change.2.2 _ _ (by decide) (by decide)).trans link,?_,e,y,hy,pt,
    (change.2.2 _ _ (by decide) (by decide)).trans slot⟩
  rw [change.2.2 _ 4 (by decide) (by decide)]
  exact shell

theorem hop (ready : Merger.Physical.SharedHandle.Creation.Ready m I i j k P Q entries) (links : Anchors m.heap P Q A B)
    (present : x.point∈I.points)
    (ref : Wire.word m.heap x.addr 3=some (.ptr (locate entries x.point))) :
    Hop m.heap A B x := by
  obtain ⟨e,he,pt,index⟩ := ready.item (Compact.points_of_ready ready present)
  obtain ⟨_,valid⟩ := (ready.refs e he).1
  have trace (b : Bool) (z : Vertex) (side : e.group.owners.atSide b=some z) :
      ∃y∈pair A B b,y.point=x.point ∧ Wire.word m.heap z.addr 7=some (.ptr y.addr) := by
    have hit : z∈pair P Q b := by
      unfold pair
      rw [←ready.side b]
      exact List.mem_filterMap.mpr ⟨e,he,side⟩
    obtain ⟨y,hy,eq,data⟩ := links _ _ hit
    exact ⟨_,hy,eq.trans ((valid.rows b z side).1.trans pt),data⟩
  have left := valid.shell false
  rw [←index] at ref
  cases hl : e.group.owners.atSide false with
  | some z =>
    rw [hl] at left
    exact ⟨e.addr,z.addr,.ptr z.addr,ref,left,by simp,false,trace _ _ hl⟩
  | none =>
    rw [hl] at left
    obtain ⟨b,z,side,_⟩ := valid.owned
    cases b
    · simp [hl] at side
    have right := valid.shell true
    rw [side] at right
    exact ⟨e.addr,z.addr,.nil,ref,left,by simp;exact right,true,trace _ _ side⟩

theorem hops (data : Compact.Stored d i j k P Q v.after loc t.heap)
    (links : Anchors t.heap P Q A B)
    (part : Piece d t.heap report_ (t.reg 0) X loc) :
    ∀x∈X,Hop t.heap A B x := by
  obtain ⟨reg,entries,ready,names⟩ := data.1.expose
  intro x hx
  have inside := upperVertices_subset _ (mem_upperChain.mp (exposed part hx))
  refine hop ready links inside ?_
  rw [names _ (Compact.points_of_ready ready inside)]
  exact part.ref _ hx

end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
