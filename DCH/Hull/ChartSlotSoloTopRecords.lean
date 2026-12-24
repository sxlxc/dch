module

public import DCH.Hull.ChartSlotSoloTopStep
import Mathlib.Tactic

/-! Each promoted cell reaches the lower occurrence directly. Its locator is distinct from both threaded shells and stores the exact left-only ownership fields. -/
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

open Merger.Physical (Extends)
open Merger.Physical.SourceSplice.Extends (read)
structure Promotion where
  child : Cell
  shell : ℕ
  slot : ℕ
  loc : ℕ

namespace Promotion
variable (z : Promotion)
def source : Cell := ⟨z.shell,z.child.base,z.child.point⟩
def top : Cell := ⟨z.slot,z.child.base,z.child.point⟩
def item : Item := ⟨.left z.source,z.loc⟩

structure Token (H : Rows 9) (dir : ℕ) (x : Cell) (h : ℕ) : Prop where
  owner : FingerTree.Code.read H x.addr 2=some (.ptr h)
  name : FingerTree.Code.read H h 0=some (.ptr x.base)
  seen : FingerTree.Code.read H h 2=some (.ptr h)
  left : FingerTree.Code.read H h 3=some (.ptr x.addr)
  right : FingerTree.Code.read H h 4=some .nil
  parent : FingerTree.Code.read H h 8=some (.ptr dir)

structure Stored (H : Rows 9) (node dir : ℕ) (z : Promotion) : Prop where
  entry : Token H dir z.source z.loc
  tag : FingerTree.Code.read H z.shell 3=some (.ptr z.loc)
  loc : FingerTree.Code.read H z.slot 3=some (.ptr z.loc)
  parent : FingerTree.Code.read H z.slot 2=some (.ptr node)
  down : FingerTree.Code.read H z.slot 5=some (.ptr z.child.addr)

theorem Stored.more {z : Promotion} (original : Stored H node dir z)
    (ext : Extends H K) : Promotion.Stored K node dir z := by
  obtain ⟨⟨own,b,seen,left,right,ptr⟩,tag,name,parent,down⟩ := original
  exact ⟨⟨Merger.Physical.SourceSplice.Extends.read ext own,Merger.Physical.SourceSplice.Extends.read ext b,Merger.Physical.SourceSplice.Extends.read ext seen,Merger.Physical.SourceSplice.Extends.read ext left,Merger.Physical.SourceSplice.Extends.read ext right,Merger.Physical.SourceSplice.Extends.read ext ptr⟩,
    Merger.Physical.SourceSplice.Extends.read ext tag,Merger.Physical.SourceSplice.Extends.read ext name,Merger.Physical.SourceSplice.Extends.read ext parent,Merger.Physical.SourceSplice.Extends.read ext down⟩

end Promotion

open Promotion
variable {zs : List Promotion}

def aside (zs : List Promotion) := zs.map source
def above (zs : List Promotion) := zs.map top

structure Prepared (H K : Rows 9) (node dir : ℕ) (zs : List Promotion) : Prop where
  more : Extends H K
  left : Merger.Physical.Chain K 1 (aside zs)
  upper : Merger.Physical.Chain K 1 (above zs)
  issued : ∀z∈zs,Promotion.Stored K node dir z
  fresh : ∀z∈zs,z.slot∉H.keys ∧ z.shell∉H.keys ∧ z.loc∉H.keys
  apart : (zs.map Promotion.slot).Disjoint (zs.map Promotion.shell++zs.map Promotion.loc) ∧
    (zs.map Promotion.shell).Disjoint (zs.map Promotion.loc)

theorem nil (H : Rows 9) (node dir : ℕ) : Prepared H H node dir [] :=
  ⟨fun _ _ => id,trivial,trivial,by simp,by simp,by simp⟩

def promoted (H : Rows 9) (x : Cell) (dir : ℕ) (v : Word) : Promotion :=
  ⟨x,newest H,newest (insertPair H x.base dir v),address H⟩

structure Added (H K : Rows 9) (node dir : ℕ) (z : Promotion) (w v : Word) : Prop where
  more : Extends H K
  new_ : z.slot∉H.keys ∧ z.shell∉H.keys ∧ z.loc∉H.keys
  distinct : z.slot≠z.shell ∧ z.slot≠z.loc ∧ z.shell≠z.loc
  live : Promotion.Stored K node dir z
  top : ∃r,K.lookup z.slot=some r ∧ r 0=.ptr z.child.base ∧ r 1=w
  shell : ∃r,K.lookup z.shell=some r ∧ r 0=.ptr z.child.base ∧ r 1=v

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
