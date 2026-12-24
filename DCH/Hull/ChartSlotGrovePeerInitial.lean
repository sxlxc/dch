module

public import DCH.Hull.ChartSlotGrovePeerTurn
public import DCH.Hull.ChartSlotGrovePeerBlank
public import DCH.Hull.ChartSlotGrovePeerStack
public import DCH.Hull.ChartSlotGroveIndexTrack
import Mathlib.Tactic

/-! The entire downward walk, first pair of replacements and all subsequent upward pairs preserve every untouched tree. -/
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


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

open Merger.Physical (Base)
open JoinDelete.Physical.JoinVisibility (HullList)
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SourceSplice (Extends.read)

open Merger.Physical.SharedHandle.Alignment (Item)
variable {I : Merger.Inputs} {dir : ℕ}

open Operand.Index

variable {e : Destination hs ranks d p K} {src dst : Descent.Machine}
open Merger.Physical.SourceSplice (setField)

theorem bottom_frame (run : Replaced hs ranks d p H node x n src dst L e S)
    (mem : i∈H.keys) (off : ¬ActiveRow H i p)
    (spare : i∈e.scene.pair.issued.ownedRows → i=e.scene.leaf)
    (f : Fin 9) (guard : f≠6 ∨ Operand.Index.Address H i) : Wire.word L i f=Wire.word H i f := by
  obtain ⟨a,done_⟩ := run.run
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res,_,snd,_⟩ := done_.result.path.records
  obtain ⟨_,sent⟩ := res.issued.old
  have free := safe e run.trace.enclosed off
  have eq := unchanged run.trace (Extends.refl _) off
  have live : i∈K.keys := by rw [run.links.keys];exact mem
  have use : f≠6 ∨ Operand.Index.Address K i := by
    simp only [Operand.Index.Address,Wire.word,FingerTree.Code.read,eq]
    exact guard
  have kept := (sent_safe sent free f use).trans
    (congrArg (Option.map (fun u : Fin 9 → Word => u f)) eq)
  by_cases hi : i∈e.scene.pair.issued.ownedRows
  · have same := spare hi
    subst i
    exact (snd.leaf_untouched e.scene.other_side
      (header_private e.scene (by simp)) f).trans kept
  exact (snd.external e.scene.other_side i live hi f).trans kept

theorem Sound.initial (run : Replaced hs ranks d p H node x n src dst L e S) :
    Sound H L e.scene.lines := by
  refine ⟨run.untouched e.scene.privateHeaders,?_⟩
  intro i hi miss
  refine bottom_frame run hi (miss _ (upperVertices_subset _ (mem_upperChain.mp e.scene.hit))) ?_
  intro owned
  by_contra ne
  obtain ⟨q,hq,tag⟩ := active e.scene run.trace.enclosed owned ne
  exact miss q hq tag

theorem protection (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) : Protection hs ranks d p Sound :=
  ⟨Sound.sibling,Sound.turn,Sound.initial,Sound.toOutsideTree⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
