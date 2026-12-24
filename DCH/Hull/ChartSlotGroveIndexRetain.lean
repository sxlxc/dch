module

public import DCH.Hull.ChartSlotGroveIndexRelay
import Mathlib.Tactic

/-! The splice retains every surviving public shell, so every old private anchor still resolves to its actual operand. -/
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


def Preserved (H : Rows 9) (node : ℕ) (old : List Vertex) (p : Point) :=
  ∀Y,Thread H node Y → ∀x∈old,x.point≠p → x∈Y

theorem preserved (chain : Thread H node (A++X++B)) (before : Y=A++x::B)
    (hit : x.point=p) : Preserved H node Y p := by
  intro U rows y hy ne
  rw [before] at hy
  have inList : y∈A++X++B := by
    have different : y≠x := fun eq => ne (eq ▸ hit)
    simp only [List.mem_append,List.mem_cons] at hy ⊢
    tauto
  have heads := Option.some.inj ((Wire.thread_head chain).symm.trans (Wire.thread_head rows))
  have ids := Compact.same_ids chain.cells rows.cells heads
  have mem := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) inList
  rw [ids] at mem
  obtain ⟨z,hz,addr⟩ := List.mem_map.mp mem
  have one := Merger.Physical.SourceSplice.Chain.hasPayload chain.cells inList
  have two := Merger.Physical.SourceSplice.Chain.hasPayload rows.cells hz
  have pt := Merger.Physical.SourceSplice.shell_same two one addr
  have base : z.base=y.base := Word.ptr.inj (Option.some.inj
    ((show Wire.word H y.addr 0=some (.ptr z.base) by rw [←addr];exact two.1).symm.trans one.1))
  have same : z=y := by cases z;cases y;simp_all only
  exact same ▸ hz

theorem retained (done_ : Complete v w s c skipped P Q) :
    Preserved c.heap v.root v.pair.fork.upper p := by
  obtain ⟨t,u,X,Y,loc,name,A,B,E,F,K,res,end_,scan,_,_⟩ := done_.record
  exact preserved (scan.thread end_.upper.thread) end_.input.top v.px

/-- The lower cache's private occurrences retain a pointer to every
source shell, including hidden points. -/
def Old (v : Layer hs ranks d p H) :=
  let c := v.pair.fork.lowerCache
  Anchors H c.a c.b v.leftCells v.rightCells

abbrev Left (v : Layer hs ranks d p H) (Y : List Vertex) :=
  if v.side then v.leftCells else Y

abbrev Right (v : Layer hs ranks d p H) (Y : List Vertex) :=
  if v.side then Y else v.rightCells

theorem survive (pending : Dormant v K w)
    (active : Preserved J v.nodeOf (pair v.leftCells v.rightCells v.side) p)
    (rows : Thread J v.nodeOf Y) (old : Old v) :
    let c := v.pair.fork.lowerCache
    ArenaEdit.Survivors K c.a c.b (Left v Y) (Right v Y) p := by
  intro c side x hx ne
  obtain ⟨y,hy,pt,ref⟩ := old side x hx
  have entry : x.addr∈c.rows := by
    have mem : x∈c.a++c.b := by
      cases side
      · exact List.mem_append_left _ hx
      · exact List.mem_append_right _ hx
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem))
  have eq := pending.records _ (v.pair.private_ (List.mem_append_left _ entry)) 7 (.inl (by decide))
  refine ⟨y,?_,pt,eq.trans ref⟩
  by_cases which : side=v.side
  · subst side
    have now := active Y rows _ hy (fun hit => ne (pt.symm.trans hit))
    cases h : v.side <;> simpa [pair,Left,Right,h] using now
  cases side <;> cases h : v.side <;> simp [h] at which <;> simp [pair,Left,Right,h] <;> exact hy

end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
